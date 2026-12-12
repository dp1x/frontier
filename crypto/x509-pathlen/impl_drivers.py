"""Shared drivers for the four validation cores used by the pathLen matrix.

The inherited adapters (`adapter_webpki.py`, `adapter_certvalidator.py`) each
embed their own driver.  Adding two more cores that way would have produced four
slightly different call conventions and four slightly different reason
classifiers, which is how a matrix stops being comparable.  This module holds
one driver per core and one classifier per core, and every runner imports them.

Cores and what they actually are:

  cryptography  pyca/cryptography 50.0.1's in-tree Rust crate
                (cryptography-x509-verification 0.50.1).  Driven through
                ``build_server_verifier``, so the target must carry a
                subjectAltName and must not assert keyCertSign; those are
                server-policy obligations, not path-length rules, and cells
                rejected for them are classified as such rather than being
                read as path-length results.
  certvalidator wbond/certvalidator 0.11.1, a pure-Python transcription of
                RFC 5280 6.1.  ``validate_path`` only -- the TLS hostname layer
                is deliberately not consulted.
  openssl       the ``openssl verify`` CLI.  Configuration matters here: the
                default policy and ``-x509_strict`` are different code paths,
                so both are measured and reported separately.
  go            Go's ``crypto/x509`` via a small stdlib-only program
                (``go_verify.go``).  ``ExtKeyUsageAny`` and no DNSName, so the
                result is the path check rather than a TLS policy check.

Every driver returns ``(verdict, detail)`` where ``verdict`` is ``ACCEPT``,
``REJECT``, ``NOT_RUN`` or ``BLOCKED``, and the caller derives the reason class
with the matching classifier.  A driver never decides a reason class itself: the
class is a property of the message, and keeping the two apart is what lets a
reviewer re-classify the recorded text.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import tempfile
from datetime import datetime
from pathlib import Path

DETAIL_CAP = 400

# ---------------------------------------------------------------------------
# Reason classes
# ---------------------------------------------------------------------------
#
# Only `path_len` is admissible as path-length evidence.  The remaining classes
# exist so that an inadmissible cell can be *named* as a different rejection
# instead of being reported as an unexplained one.

PATH_LEN = "path_len"
SIGNATURE = "signature"
KEY_USAGE = "key_usage"
CA_STATUS = "ca_status"
NAME = "name"
POLICY = "policy"
VALIDITY = "validity"
TRUST_ANCHOR = "trust_anchor"
OTHER = "other"

#: OpenSSL `openssl verify` error codes, from `openssl verify -help` and the
#: X509_V_ERR_* enumeration.  Recorded numerically as well as textually because
#: the text is localised in some builds.
OPENSSL_CODES = {
    2: "unable to get issuer certificate",
    7: "certificate signature failure",
    9: "certificate is not yet valid",
    10: "certificate has expired",
    18: "self-signed certificate",
    19: "self-signed certificate in certificate chain",
    20: "unable to get local issuer certificate",
    21: "unable to verify the first certificate",
    22: "certificate chain too long",
    23: "certificate revoked",
    24: "invalid CA certificate",
    25: "path length constraint exceeded",
    26: "unsupported certificate purpose",
    32: "subject key identifier mismatch",
    34: "unhandled critical extension",
    35: "key usage does not include certificate signing",
    37: "invalid non-critical extension",
}

_CODE_CLASS = {
    7: SIGNATURE,
    24: CA_STATUS,
    25: PATH_LEN,
    26: POLICY,
    35: KEY_USAGE,
    34: OTHER,
    37: OTHER,
    2: TRUST_ANCHOR,
    20: TRUST_ANCHOR,
    21: TRUST_ANCHOR,
    19: TRUST_ANCHOR,
    9: VALIDITY,
    10: VALIDITY,
}


def _low(text: str) -> str:
    return " ".join(text.split()).lower()


def classify_pyca(detail: str) -> str:
    low = _low(detail)
    if "path length" in low or "pathlen" in low:
        return PATH_LEN
    if "signature" in low:
        return SIGNATURE
    if "keyusage" in low or "key_cert_sign" in low or "keycertsign" in low:
        return KEY_USAGE
    if "subjectaltname" in low or "subject alt" in low:
        return NAME
    if "eku" in low or "extended key usage" in low:
        return POLICY
    if "basic" in low and "constraint" in low:
        return CA_STATUS
    if "expired" in low or "not yet valid" in low or "validity" in low:
        return VALIDITY
    if "unknown authority" in low or "unknown issuer" in low:
        return TRUST_ANCHOR
    return OTHER


def classify_certvalidator(detail: str) -> str:
    low = _low(detail)
    if "path length" in low or "pathlen" in low:
        return PATH_LEN
    if "self-issued" in low or "self_issued" in low:
        return OTHER
    if "signature" in low:
        return SIGNATURE
    if "key usage" in low or "key_usage" in low or "keycertsign" in low:
        return KEY_USAGE
    if "not a ca" in low or "basic constraints" in low or "not ca" in low:
        return CA_STATUS
    if "hostname" in low or "subjectaltname" in low or "common name" in low:
        return NAME
    if "not valid for" in low or "expired" in low or "not yet valid" in low:
        return VALIDITY
    if "unable to get local issuer" in low or "unknown" in low and "issuer" in low:
        return TRUST_ANCHOR
    return OTHER


_OPENSSL_ERR = re.compile(r"error (\d+) at (\d+) depth lookup: (.*)")


def classify_openssl(detail: str) -> str:
    """Classify from the numeric code, falling back to the message text.

    The numeric code is the primary signal: OpenSSL's prose is stable in the
    English build but the code is the API contract.
    """
    match = _OPENSSL_ERR.search(detail)
    if match:
        code = int(match.group(1))
        if code in _CODE_CLASS:
            return _CODE_CLASS[code]
        return OTHER
    low = _low(detail)
    if "path length" in low:
        return PATH_LEN
    if "signature" in low:
        return SIGNATURE
    return OTHER


def classify_go(detail: str) -> str:
    low = _low(detail)
    if "too many intermediates for path length constraint" in low:
        return PATH_LEN
    if "invalid signature" in low or "signature algorithm" in low:
        return SIGNATURE
    if "not authorized to sign other certificates" in low:
        return KEY_USAGE
    if "certificate signed by unknown authority" in low:
        return TRUST_ANCHOR
    if "incompatible key usage" in low:
        return POLICY
    if "expired or is not yet valid" in low:
        return VALIDITY
    if "is a ca certificate" in low:
        return OTHER
    return OTHER


# ---------------------------------------------------------------------------
# cryptography (pyca, in-tree Rust core)
# ---------------------------------------------------------------------------


def run_cryptography(anchor_der: bytes, chain_ders: list[bytes],
                     at_time: datetime) -> tuple[str, str]:
    from cryptography import x509
    from cryptography.x509.verification import DNSName, PolicyBuilder, Store

    try:
        anchor = x509.load_der_x509_certificate(anchor_der)
        chain = [x509.load_der_x509_certificate(d) for d in chain_ders]
        policy = (PolicyBuilder().store(Store([anchor])).time(at_time)
                  .build_server_verifier(DNSName("example.invalid")))
        policy.verify(chain[-1], chain[:-1])
        return "ACCEPT", ""
    except Exception as exc:  # noqa: BLE001 - the message IS the observation
        return "REJECT", " ".join(str(exc).split())[:DETAIL_CAP]


# ---------------------------------------------------------------------------
# certvalidator (wbond, pure Python)
# ---------------------------------------------------------------------------


def run_certvalidator(anchor_der: bytes, chain_ders: list[bytes],
                      at_time: datetime) -> tuple[str, str]:
    """certvalidator's SINGLE-PATH validator, applied to the path given.

    ``validate_path`` walks the ``ValidationPath`` it is handed, in order, and
    checks each certificate's signature against the previous certificate
    (``validate.py:299-301``).  The caller therefore supplies the path, and the
    caller's order is the path order: a reversed list is not a certification
    path and will be rejected for a signature reason.  That is a precondition,
    not a behaviour of certvalidator -- see :func:`run_certvalidator_builder`
    for the component that builds paths itself.
    """
    try:
        from asn1crypto import x509 as asn1_x509
        from certvalidator import validate_path as cv_validate_path
        from certvalidator.context import ValidationContext
        from certvalidator.path import ValidationPath
    except ImportError as exc:  # pragma: no cover - reported, not hidden
        return "NOT_RUN", f"certvalidator import failed: {exc}"

    try:
        anchor = asn1_x509.Certificate.load(anchor_der)
        ctx = ValidationContext(trust_roots=[anchor], moment=at_time,
                                allow_fetching=False)
        # ValidationPath(anchor) prepends the anchor, so it sits at index 0;
        # appending the chain in anchor-first order then yields anchor, cert1, ...
        # which is the order certvalidator's validate.py walks.
        path = ValidationPath(anchor)
        for der in chain_ders:
            path.append(asn1_x509.Certificate.load(der))
        cv_validate_path(ctx, path)
        return "ACCEPT", ""
    except Exception as exc:  # noqa: BLE001
        return "REJECT", " ".join(str(exc).split())[:DETAIL_CAP]


def run_certvalidator_builder(anchor_der: bytes, chain_ders: list[bytes],
                              at_time: datetime) -> tuple[str, str]:
    """certvalidator's PATH BUILDER, given an unordered set of intermediates.

    ``CertificateValidator`` calls ``certificate_registry.build_paths()`` with an
    *unordered* intermediate list and validates every candidate path it builds,
    preferring a non-signature exception when all of them fail
    (``certvalidator/__init__.py:96-138``).  This is the component an
    order-sensitivity claim is about; ``validate_path`` is not, because it never
    builds anything.

    ``validate_usage(set())`` still runs ``_validate_path()`` first and then a
    usage check with no required usages, so the verdict is the path verdict.
    """
    try:
        from asn1crypto import x509 as asn1_x509
        from certvalidator import CertificateValidator
        from certvalidator.context import ValidationContext
    except ImportError as exc:  # pragma: no cover - reported, not hidden
        return "NOT_RUN", f"certvalidator import failed: {exc}"

    try:
        anchor = asn1_x509.Certificate.load(anchor_der)
        ctx = ValidationContext(trust_roots=[anchor], moment=at_time,
                                allow_fetching=False)
        intermediates = [asn1_x509.Certificate.load(d) for d in chain_ders[:-1]]
        leaf = asn1_x509.Certificate.load(chain_ders[-1])
        CertificateValidator(leaf, intermediate_certs=intermediates,
                             validation_context=ctx).validate_usage(set())
        return "ACCEPT", ""
    except Exception as exc:  # noqa: BLE001
        return "REJECT", " ".join(str(exc).split())[:DETAIL_CAP]


# ---------------------------------------------------------------------------
# OpenSSL CLI
# ---------------------------------------------------------------------------


def openssl_available() -> tuple[bool, str]:
    exe = shutil.which("openssl")
    if not exe:
        return False, "openssl not on PATH"
    try:
        out = subprocess.run([exe, "version"], capture_output=True, text=True,
                             timeout=30)
        return True, out.stdout.strip() or out.stderr.strip()
    except Exception as exc:  # noqa: BLE001
        return False, f"openssl version failed: {exc}"


def run_openssl(workdir: Path, anchor_der: bytes, chain_ders: list[bytes],
                at_time: datetime, strict: bool = False) -> tuple[str, str, str]:
    """Verify one chain with the ``openssl verify`` CLI.

    ``-purpose any`` removes the TLS-purpose check, which is not the rule under
    test.  ``-no-CApath``/``-no-CAstore`` keep the ambient trust store out of
    the result, so the only trust input is the case's own anchor.
    """
    exe = shutil.which("openssl")
    if not exe:
        return "NOT_RUN", "openssl not on PATH", ""
    workdir.mkdir(parents=True, exist_ok=True)
    anchor_pem = workdir / "anchor.pem"
    anchor_pem.write_bytes(_pem(anchor_der))
    inter_pem = workdir / "intermediates.pem"
    inter_pem.write_bytes(b"".join(_pem(d) for d in chain_ders[:-1]))
    leaf_pem = workdir / "leaf.pem"
    leaf_pem.write_bytes(_pem(chain_ders[-1]))

    cmd = [exe, "verify", "-CAfile", str(anchor_pem),
           "-untrusted", str(inter_pem),
           "-attime", str(int(at_time.timestamp())),
           "-purpose", "any", "-no-CApath", "-no-CAstore"]
    if strict:
        cmd.append("-x509_strict")
    cmd.append(str(leaf_pem))

    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    except Exception as exc:  # noqa: BLE001
        return "BLOCKED", f"openssl verify failed to run: {exc}", " ".join(cmd)

    text = " ".join((proc.stdout + " " + proc.stderr).split())
    verdict = "ACCEPT" if proc.returncode == 0 else "REJECT"
    return verdict, f"exit={proc.returncode} {text}"[:DETAIL_CAP], " ".join(cmd)


def _pem(der: bytes) -> bytes:
    import base64

    body = base64.encodebytes(der).replace(b"\n", b"")
    lines = [body[i:i + 64] for i in range(0, len(body), 64)]
    return (b"-----BEGIN CERTIFICATE-----\n" + b"\n".join(lines)
            + b"\n-----END CERTIFICATE-----\n")


# ---------------------------------------------------------------------------
# Go crypto/x509
# ---------------------------------------------------------------------------


def go_available() -> tuple[bool, str]:
    exe = shutil.which("go")
    if not exe:
        return False, "go not on PATH"
    try:
        out = subprocess.run([exe, "version"], capture_output=True, text=True,
                             timeout=60)
        return True, out.stdout.strip() or out.stderr.strip()
    except Exception as exc:  # noqa: BLE001
        return False, f"go version failed: {exc}"


def run_go_batch(cases: list[dict], go_src: Path,
                 at_time: datetime) -> tuple[dict[str, tuple[str, str]], str]:
    """Run every case through one invocation of the Go verifier.

    ``cases`` is a list of ``{"id", "anchor_der", "chain_ders"}``.  The batch
    shape is deliberate: compiling and starting one Go program per case would
    add a minute of wall clock for no additional information.
    """
    exe = shutil.which("go")
    if not exe:
        return {c["id"]: ("NOT_RUN", "go not on PATH") for c in cases}, ""

    workdir = Path(tempfile.mkdtemp(prefix="x509-go-"))
    try:
        spec = {"verify_time": at_time.isoformat(), "cases": []}
        for case in cases:
            names = []
            anchor_name = f"{case['id']}__anchor.der"
            (workdir / anchor_name).write_bytes(case["anchor_der"])
            chain_names = []
            for index, der in enumerate(case["chain_ders"]):
                name = f"{case['id']}__c{index}.der"
                (workdir / name).write_bytes(der)
                chain_names.append(name)
            names.extend(chain_names)
            spec["cases"].append({"id": case["id"], "anchor": anchor_name,
                                  "path": chain_names})
        spec_path = workdir / "spec.json"
        spec_path.write_text(json.dumps(spec), encoding="utf-8")

        proc = subprocess.run([exe, "run", str(go_src), str(spec_path),
                               str(workdir)],
                              capture_output=True, text=True, timeout=300)
        if proc.returncode != 0:
            detail = " ".join((proc.stdout + " " + proc.stderr).split())[:DETAIL_CAP]
            return ({c["id"]: ("BLOCKED", f"go run failed: {detail}")
                     for c in cases}, " ".join(proc.args))
        results: dict[str, tuple[str, str]] = {}
        for line in proc.stdout.splitlines():
            line = line.strip()
            if not line:
                continue
            row = json.loads(line)
            detail = row.get("error", "")
            if row.get("reason"):
                detail = f"{detail} [{row['reason']}]"
            if row.get("cert_cn"):
                digest = (row.get("cert_sha256") or "")[:16]
                detail = f"{detail} cert={row['cert_cn']}#{digest}"
            results[row["id"]] = (row["verdict"], " ".join(detail.split())[:DETAIL_CAP])
        for case in cases:
            results.setdefault(case["id"], ("BLOCKED", "no output from go verifier"))
        return results, " ".join(proc.args)
    finally:
        shutil.rmtree(workdir, ignore_errors=True)


def tool_version(cmd: str) -> str:
    exe = shutil.which(cmd)
    if not exe:
        return f"{cmd}: not found"
    try:
        out = subprocess.run([exe, "version"], capture_output=True, text=True,
                             timeout=60)
        return " ".join((out.stdout + out.stderr).split())[:200]
    except Exception as exc:  # noqa: BLE001
        return f"{cmd}: version failed: {exc}"


def env_fingerprint() -> dict:
    import platform
    import sys

    return {
        "python": sys.version.split()[0],
        "platform": platform.platform(),
        "openssl_cli": tool_version("openssl"),
        "go": tool_version("go"),
        "goos": os.environ.get("GOOS", ""),
        "goarch": os.environ.get("GOARCH", ""),
    }
