"""Adjudication matrix: the three contested pathLen families, four cores.

The inherited evidence covers the 20-case corpus and an 8-case minimal
counterfactual on two cores.  The questions that were left open were specific:

  * the trust-anchor sweep over ``pathLenConstraint`` in {absent, 1, 0}, which
    rev-2026-0021 records as "DESIGNED and specified ... but was NOT EXECUTED";
  * the self-issued T1..T5 family, which had been run only through Go and
    OpenSSL;
  * whether the discriminating minimal case C2_si_pl0 behaves the same way on
    cores that were not part of the original cohort.

This module answers them in one place, with one driver set (``impl_drivers``) so
that a cell is comparable across cores.  Three families:

  MIN     the 8 minimal_chain cases, with the two competing oracles' verdicts.
  ANCHOR  one chain per anchor constraint, where the three anchors share a KEY
          and a DN and differ ONLY in the BasicConstraints pathLenConstraint
          value.  The ICA and EE DER are therefore byte-identical across the
          three cells of a depth, so "the anchor's own constraint" is the only
          variable at DER level -- which is what the earlier review said was
          missing.
  T       the committed T1..T5 self-issued family (crypto/x509-pathlen/
          selfissued/certs), loaded from committed DER and checked against the
          committed manifest hashes before use.

Expected verdicts come from RFC 5280 6.1 as transcribed in ``minimal_oracle``,
not from any implementation.  The anchor family's expectation is the 6.1
baseline: the anchor "is not included as part of the prospective certification
path", so no anchor constraint can change the verdict and all six cells are
expected ACCEPT.

Usage::

    python crypto/x509-pathlen/adjudication_matrix.py --out <dir>
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import impl_drivers as drv  # noqa: E402
from cryptography import x509  # noqa: E402
from cryptography.hazmat.primitives import hashes, serialization  # noqa: E402
from cryptography.hazmat.primitives.asymmetric import ec  # noqa: E402
from cryptography.x509.oid import ExtendedKeyUsageOID, NameOID  # noqa: E402
from minimal_chain import build as build_minimal  # noqa: E402
from minimal_oracle import Node, walk, walk_H2  # noqa: E402

NOT_BEFORE = dt.datetime(2024, 1, 1, tzinfo=dt.UTC)
NOT_AFTER = dt.datetime(2035, 1, 1, tzinfo=dt.UTC)
VERIFY_TIME = dt.datetime(2025, 6, 1, 12, 0, 0, tzinfo=dt.UTC)
SEED = 20261125

_P256_ORDER = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551


def _key(tag: str) -> ec.EllipticCurvePrivateKey:
    width = (_P256_ORDER.bit_length() + 7) // 8
    value = int.from_bytes(hashlib.shake_256(f"{SEED}:{tag}".encode()).digest(width), "big")
    while value == 0 or value >= _P256_ORDER:
        value = int.from_bytes(
            hashlib.shake_256(f"{SEED}:{tag}:retry".encode()).digest(width), "big")
    return ec.derive_private_key(value, ec.SECP256R1())


# ---------------------------------------------------------------------------
# Family ANCHOR
# ---------------------------------------------------------------------------


def _issue(subject_cn: str, issuer_cn: str, subject_key, signing_key,
           *, ca: bool, pathlen: int | None, serial: int,
           issuer_der: bytes | None = None, san: bool = False) -> bytes:
    """Build one certificate, with the extensions every core requires.

    The AuthorityKeyIdentifier is not decoration.  Both pyca's crate and
    ``openssl verify -x509_strict`` reject a chain whose non-anchor certificates
    lack it ("2.5.29.35: Certificate is missing required extension" and
    "error 85 ... Missing Authority Key Identifier"), and the first version of
    this sweep omitted it.  That made every sweep cell an artifact of the
    harness rather than a pathLen measurement -- the same defect
    ``minimal_chain``'s docstring records from an earlier corpus.
    """
    builder = (
        x509.CertificateBuilder()
        .subject_name(x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, subject_cn)]))
        .issuer_name(x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, issuer_cn)]))
        .public_key(subject_key.public_key())
        .serial_number(serial)
        .not_valid_before(NOT_BEFORE)
        .not_valid_after(NOT_AFTER)
        .add_extension(x509.BasicConstraints(ca=ca, path_length=pathlen), critical=True)
        .add_extension(x509.KeyUsage(
            digital_signature=not ca, content_commitment=not ca,
            key_encipherment=not ca, data_encipherment=False, key_agreement=False,
            key_cert_sign=ca, crl_sign=ca, encipher_only=False, decipher_only=False),
            critical=True)
        .add_extension(
            x509.SubjectKeyIdentifier.from_public_key(subject_key.public_key()),
            critical=False)
    )
    if issuer_der is None:
        # Self-signed: its own key is the authority.
        builder = builder.add_extension(
            x509.AuthorityKeyIdentifier.from_issuer_public_key(
                subject_key.public_key()), critical=False)
    else:
        issuer_ski = x509.load_der_x509_certificate(issuer_der).extensions \
            .get_extension_for_class(x509.SubjectKeyIdentifier).value
        builder = builder.add_extension(
            x509.AuthorityKeyIdentifier.from_issuer_subject_key_identifier(issuer_ski),
            critical=False)
    if san:
        builder = builder.add_extension(
            x509.SubjectAlternativeName([x509.DNSName("example.invalid")]),
            critical=False)
        builder = builder.add_extension(
            x509.ExtendedKeyUsage([ExtendedKeyUsageOID.SERVER_AUTH]), critical=False)
    return builder.sign(private_key=signing_key, algorithm=hashes.SHA256()
                        ).public_bytes(serialization.Encoding.DER)


def build_anchor_family() -> list[dict]:
    """Three anchors differing in pathLenConstraint and serial, and nothing else.

    The anchor KEY and DN are shared, so its SubjectKeyIdentifier -- and
    therefore every AKI derived from it -- is identical across variants, and the
    ICA and EE DER are byte-identical across the three anchor cells of a depth.
    What differs between the three anchors is ``pathLenConstraint``, the serial
    (1000 / 1001 / 1002, so they are three distinct certificates under RFC 5280
    4.1.2.2 rather than one certificate with two encodings), and the signature
    over the resulting TBS.  The serial is not path-validation-relevant; it is
    distinct because two certificates with one issuer DN and one serial is a
    defect in its own right.
    """
    k_root = _key("anchor-root")
    k_ica = _key("anchor-ica")
    k_ica2 = _key("anchor-ica2")
    k_ee1 = _key("anchor-ee1")
    k_ee2 = _key("anchor-ee2")

    anchors = {}
    for label, pathlen, serial in (("absent", None, 1000), ("pl1", 1, 1001),
                                   ("pl0", 0, 1002)):
        anchors[label] = _issue("Sweep Root", "Sweep Root", k_root, k_root,
                                ca=True, pathlen=pathlen, serial=serial)

    ica = _issue("Sweep ICA", "Sweep Root", k_ica, k_root,
                 ca=True, pathlen=None, serial=2001, issuer_der=anchors["absent"])
    ica2 = _issue("Sweep ICA2", "Sweep ICA", k_ica2, k_ica,
                  ca=True, pathlen=None, serial=2002, issuer_der=ica)
    ee_1int = _issue("Sweep EE 1int", "Sweep ICA", k_ee1, k_ica,
                     ca=False, pathlen=None, serial=3001, issuer_der=ica, san=True)
    ee_2int = _issue("Sweep EE 2int", "Sweep ICA2", k_ee2, k_ica2,
                     ca=False, pathlen=None, serial=3002, issuer_der=ica2, san=True)

    # The chain certificates are built once and reused by all three anchor
    # cells, so their DER cannot vary with the anchor's constraint.  The three
    # anchor certificates carry distinct serials and differ in BasicConstraints
    # pathLenConstraint; no other path-validation-relevant field varies.
    for label, der in anchors.items():
        parsed = x509.load_der_x509_certificate(der)
        bc = parsed.extensions.get_extension_for_class(x509.BasicConstraints).value
        assert bc.ca is True and bc.path_length == (
            None if label == "absent" else int(label[2:])), label
        assert parsed.subject == parsed.issuer, label
    return _anchor_cases(anchors, ica, ica2, ee_1int, ee_2int)


def _anchor_cases(anchors, ica, ica2, ee_1int, ee_2int) -> list[dict]:
    cases = []
    for label in ("absent", "pl1", "pl0"):
        for depth, chain in (("1int", [ica, ee_1int]),
                             ("2int", [ica, ica2, ee_2int])):
            cases.append({
                "family": "ANCHOR",
                "id": f"S_{label}_{depth}",
                "anchor_der": anchors[label],
                "chain_ders": chain,
                "expected": "ACCEPT",
                "expected_reason": "6.1: the trust anchor is not part of the path",
                "h2": "-",
                "h3": "-",
                "note": f"anchor pathLen={'absent' if label == 'absent' else label[2:]}, "
                        f"{depth[0]} intermediate(s)",
            })
    return cases


# ---------------------------------------------------------------------------
# Family MIN
# ---------------------------------------------------------------------------


def walk_count_all(path: list[Node]) -> bool:
    """A third reading: NO self-issued exemption at all (call it H3).

    Every certificate except the final one consumes a slot, self-issued or not,
    and 6.1.4 (m) still clamps.  This is not a reading of RFC 5280 -- 6.1 [A]
    says self-issued certificates "are not counted when evaluating path length"
    -- but it is the reading that two measured cores implement, and pyca's crate
    states the choice in source (lib.rs, NOTE(ww): "implementations widely
    ignore this requirement ... We choose to do the same").  Modelling it makes
    the matrix able to say WHICH reading a core implements instead of only
    whether it agrees with H1.
    """
    n = len(path)
    if n == 0:
        return False
    budget = n
    for index, node in enumerate(path):
        if index + 1 == n:
            break
        if budget <= 0:
            return False
        budget -= 1
        if node.pathlen is not None and node.pathlen < budget:
            budget = node.pathlen
    return True


def build_min_family() -> list[dict]:
    _, certs, cases = build_minimal()
    out = []
    for case in cases:
        nodes = [Node(label=certs[label].label, subject=certs[label].subject,
                      issuer=certs[label].issuer, ca=certs[label].ca,
                      pathlen=certs[label].pathlen) for label in case.path]
        h1, h2 = walk(nodes), walk_H2(nodes)
        out.append({
            "family": "MIN",
            "id": case.case_id,
            "anchor_der": certs[case.anchor].der,
            "chain_ders": [certs[label].der for label in case.path],
            "expected": "ACCEPT" if h1.accepted else "REJECT",
            "expected_reason": f"H1: {h1.reason}",
            "h2": "ACCEPT" if h2.accepted else "REJECT",
            "h3": "ACCEPT" if walk_count_all(nodes) else "REJECT",
            "note": case.isolates,
        })
    return out


# ---------------------------------------------------------------------------
# Family T (committed DER)
# ---------------------------------------------------------------------------


T_CASES = (
    ("T1", "R", ["C0", "EE_T1"], "ACCEPT",
     "R -> C(pl0) -> EE: nothing follows the constrained CA"),
    ("T2", "R", ["C0", "IC", "EE_T2"], "REJECT",
     "R -> C(pl0) -> I_C -> EE: a CA follows pathlen:0"),
    ("T3", "R", ["C0", "S_none", "EE_T3"], "ACCEPT",
     "R -> C(pl0) -> S(self-issued, no pathlen) -> EE: self-issued does not count"),
    ("T4", "R", ["C2", "S0", "IS0", "EE_T4"], "REJECT",
     "R -> C(pl2) -> S(pl0, self-issued) -> I_S -> EE: S's own clamp still binds"),
    ("T5", "R", ["C2", "S1", "IS1", "EE_T5"], "ACCEPT",
     "R -> C(pl2) -> S(pl1, self-issued) -> I_S -> EE: one slot available"),
)


def build_t_family() -> tuple[list[dict], list[str]]:
    base = HERE / "selfissued"
    manifest = json.loads((base / "manifest.json").read_text(encoding="utf-8"))
    problems: list[str] = []
    der: dict[str, bytes] = {}
    for path, expected_hash in manifest["files"].items():
        data = (base / path).read_bytes()
        got = hashlib.sha256(data).hexdigest()
        if got != expected_hash:
            problems.append(f"{path}: sha256 {got} != manifest {expected_hash}")
        # Only the DER is loaded for verification; the PEM twins share the stem
        # and would otherwise overwrite the byte source under test.
        if path.endswith(".der"):
            der[Path(path).stem] = data

    cases = []
    for case_id, anchor, path, expected, note in T_CASES:
        nodes = []
        for label in path:
            cert = x509.load_der_x509_certificate(der[label])
            bc = cert.extensions.get_extension_for_class(x509.BasicConstraints).value
            nodes.append(Node(label=label,
                              subject=cert.subject.rfc4514_string(),
                              issuer=cert.issuer.rfc4514_string(),
                              ca=bc.ca, pathlen=bc.path_length))
        h1 = walk(nodes)
        declared = "ACCEPT" if h1.accepted else "REJECT"
        if declared != expected:
            problems.append(f"{case_id}: README expects {expected}, H1 oracle says "
                            f"{declared} ({h1.reason})")
        cases.append({
            "family": "T",
            "id": case_id,
            "anchor_der": der[anchor],
            "chain_ders": [der[label] for label in path],
            "expected": expected,
            "expected_reason": note,
            "h2": "ACCEPT" if walk_H2(nodes).accepted else "REJECT",
            "h3": "ACCEPT" if walk_count_all(nodes) else "REJECT",
            "note": note,
        })
    return cases, problems


# ---------------------------------------------------------------------------
# Runner
# ---------------------------------------------------------------------------


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", default=str(HERE / "_adjudication"))
    args = parser.parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    t_cases, t_problems = build_t_family()
    cases = build_anchor_family() + build_min_family() + t_cases

    go_results, go_cmd = drv.run_go_batch(cases, HERE / "go_verify.go", VERIFY_TIME)
    openssl_ok, openssl_version = drv.openssl_available()
    go_ok, go_version = drv.go_available()

    rows = []
    for case in cases:
        meta = {k: case[k] for k in ("family", "id", "expected",
                                     "expected_reason", "h2", "h3", "note")}
        for config in ("default", "strict"):
            verdict, detail, cmd = drv.run_openssl(
                out / "openssl_work" / f"{case['family']}_{case['id']}", case["anchor_der"],
                case["chain_ders"], VERIFY_TIME, strict=(config == "strict"))
            cls = drv.classify_openssl(detail) if verdict == "REJECT" else "-"
            rows.append({**meta, "impl": "openssl", "config": config,
                         "verdict": verdict, "class": cls, "detail": detail,
                         "command": cmd})
        verdict, detail = go_results[case["id"]]
        rows.append({**meta, "impl": "go", "config": "ExtKeyUsageAny",
                     "verdict": verdict,
                     "class": drv.classify_go(detail) if verdict == "REJECT" else "-",
                     "detail": detail, "command": go_cmd})
        verdict, detail = drv.run_cryptography(case["anchor_der"], case["chain_ders"],
                                               VERIFY_TIME)
        rows.append({**meta, "impl": "cryptography", "config": "server-policy",
                     "verdict": verdict,
                     "class": drv.classify_pyca(detail) if verdict == "REJECT" else "-",
                     "detail": detail, "command": "PolicyBuilder.build_server_verifier"})
        verdict, detail = drv.run_certvalidator(case["anchor_der"], case["chain_ders"],
                                                VERIFY_TIME)
        rows.append({**meta, "impl": "certvalidator", "config": "validate_path",
                     "verdict": verdict,
                     "class": drv.classify_certvalidator(detail)
                     if verdict == "REJECT" else "-",
                     "detail": detail, "command": "certvalidator.validate_path"})

    # TSV
    columns = ["family", "id", "impl", "config", "verdict", "class", "expected",
               "h2", "h3", "detail", "expected_reason", "note"]
    lines = ["\t".join(columns)]
    for row in rows:
        lines.append("\t".join(str(row[c]).replace("\t", " ") for c in columns))
    (out / "adjudication_matrix.tsv").write_text("\n".join(lines) + "\n",
                                                 encoding="utf-8")
    (out / "adjudication_matrix.json").write_text(json.dumps({
        "generated_by": "crypto/x509-pathlen/adjudication_matrix.py",
        "verify_time": VERIFY_TIME.isoformat(),
        "env": drv.env_fingerprint(),
        "openssl_available": openssl_ok,
        "openssl_version": openssl_version,
        "go_available": go_ok,
        "go_version": go_version,
        "go_command": go_cmd,
        "t_family_manifest_problems": t_problems,
        "rows": rows,
    }, indent=2), encoding="utf-8")

    # Console: one block per family, one line per case.
    display = {
        (row["family"], row["id"], row["impl"], row["config"]):
            ("ACCEPT" if row["verdict"] == "ACCEPT"
             else f"{row['verdict']}({row['class']})")
        for row in rows
    }

    cores = (("cryptography", "server-policy"), ("certvalidator", "validate_path"),
             ("openssl", "default"), ("openssl", "strict"), ("go", "ExtKeyUsageAny"))
    for family in ("ANCHOR", "MIN", "T"):
        print(f"\n=== {family} ===")
        print(f"{'case':<12} {'exp':<7} {'pyca':<16} {'certval':<16} "
              f"{'ossl':<16} {'ossl-strict':<16} {'go':<16}")
        for case in [c for c in cases if c["family"] == family]:
            cells = [display[(family, case["id"], impl, config)]
                     for impl, config in cores]
            print(f"{case['id']:<12} {case['expected']:<7} "
                  + " ".join(f"{value:<16}" for value in cells))

    print(f"\nopenssl: {openssl_version}")
    print(f"go: {go_version}")

    # Model fit over MIN+T, where the trust anchor is unconstrained and the only
    # question is the path-length counting rule.  The anchor family is excluded
    # because every core there answers a different question (does the anchor's
    # own constraint bind) whose 6.1 answer is "no".
    pathlen_cases = [c for c in cases if c["family"] in ("MIN", "T")]
    print(f"\n=== which counting rule does each core implement? "
          f"({len(pathlen_cases)} MIN+T cells) ===")
    print(f"{'impl':<16} {'H1 (6.1 literal)':<18} {'H2 (m exempt)':<16} "
          f"{'H3 (count all)':<16} cells that differ from H1")
    for impl, config in (("cryptography", "server-policy"),
                         ("certvalidator", "validate_path"),
                         ("openssl", "default"), ("openssl", "strict"),
                         ("go", "ExtKeyUsageAny")):
        by_id = {row["id"]: row for row in rows
                 if row["impl"] == impl and row["config"] == config
                 and row["family"] in ("MIN", "T")}
        fits = {"h1": 0, "h2": 0, "h3": 0}
        diff = []
        for case in pathlen_cases:
            got = by_id[case["id"]]["verdict"]
            fits["h1"] += int(got == case["expected"])
            fits["h2"] += int(got == case["h2"])
            fits["h3"] += int(got == case["h3"])
            if got != case["expected"]:
                diff.append(f"{case['id']}={got}({by_id[case['id']]['class']})")
        label = f"{impl}/{config}" if impl == "openssl" else impl
        print(f"{label:<16} {fits['h1']:>2}/{len(pathlen_cases):<14} "
              f"{fits['h2']:>2}/{len(pathlen_cases):<12} "
              f"{fits['h3']:>2}/{len(pathlen_cases):<12} "
              f"{', '.join(diff) if diff else '-'}")

    if t_problems:
        print("\nT-family manifest/oracle problems:")
        for problem in t_problems:
            print(f"  ! {problem}")
    print(f"\nwritten to {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
