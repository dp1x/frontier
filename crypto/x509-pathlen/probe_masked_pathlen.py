"""Show that pyca's `signature` class on self-issued cells masks a pathLen verdict.

The question
------------
pyca/cryptography rejects `A2_si_pl0`, `B2_si_pl1`, `C2_si_pl0` and `T3` with
"candidates exhausted: signature does not match".  Its *verdict* set matches the
count-all model (H3) on all 13 MIN+T cells, but the recorded reason class makes
those cells inadmissible as path-length evidence.  Is the rejection a path-length
rejection that is being reported as a signature failure, or is construction
genuinely failing?

Why a perturbation answers it
-----------------------------
pyca orders candidate issuers by AKI/SKI likeliness (``lib.rs:402-418``) and, when
every candidate fails, reports the LAST error (``lib.rs:551-566``).  On a
self-issued chain the predecessor and the re-issue share a DN, so there are two
candidates for the re-issue's children: the correct parent (matching AKI) and a
sibling (not matching).  If the correct parent's chain fails at the path-length
check and the sibling then fails at the signature check, the reported error is
the signature one.

That predicts a specific, testable effect: rebuild the one certificate whose AKI
provides the ordering hint, change nothing else, replace the keyIdentifier with
20 random bytes, re-sign with the TRUE issuer's key, and pyca should report the
path-length error instead.  The rebuilt certificate is still issued by the same
key -- verified explicitly -- so a rejection cannot be blamed on a broken chain.

Two controls, both necessary:

  baseline          the unmodified chain
  rebuilt-correct   the same rebuild with the ORIGINAL keyIdentifier
                    (shows that rebuilding the certificate changes nothing)
  rebuilt-random    the rebuild with 20 random bytes
                    (the only difference from the control is the hint)

`D2_si_nolen` is the negative control: the same DN collision, no path-length
violation under either reading, so the perturbation must leave it accepted.

Usage::

    python crypto/x509-pathlen/probe_masked_pathlen.py --out <dir>
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import impl_drivers as drv  # noqa: E402
from cryptography import x509  # noqa: E402
from cryptography.hazmat.primitives import hashes, serialization  # noqa: E402
from cryptography.hazmat.primitives.asymmetric import ec  # noqa: E402
from minimal_chain import build as build_minimal  # noqa: E402

VERIFY_TIME = dt.datetime(2025, 6, 1, 12, 0, 0, tzinfo=dt.UTC)

#: case id -> (certificate whose AKI is perturbed, its true issuer, H1 verdict)
CASES = (
    ("A2_si_pl0", "A_ee_si", "A_si", "ACCEPT"),
    ("B2_si_pl1", "B_d_si", "B_si", "ACCEPT"),
    ("C2_si_pl0", "C_d_si", "C_si", "REJECT"),
    ("D2_si_nolen", "D_d_si", "D_si", "ACCEPT"),
)


def rebuild(child, issuer, key_identifier: bytes) -> tuple[bytes, bool]:
    """Rebuild ``child`` with a chosen AKI keyIdentifier, signed by ``issuer``.

    Every other field is copied from the parsed certificate, so the rebuilt
    certificate differs from the original only in that value and in the
    signature over the changed TBS.  Returns (DER, signature_verifies).
    """
    cert = child.cert
    builder = (
        x509.CertificateBuilder()
        .subject_name(cert.subject)
        .issuer_name(cert.issuer)
        .public_key(cert.public_key())
        .serial_number(cert.serial_number)
        .not_valid_before(cert.not_valid_before_utc)
        .not_valid_after(cert.not_valid_after_utc)
    )
    for extension in cert.extensions:
        if isinstance(extension.value, x509.AuthorityKeyIdentifier):
            value = x509.AuthorityKeyIdentifier(
                key_identifier=key_identifier,
                authority_cert_issuer=None,
                authority_cert_serial_number=None,
            )
        else:
            value = extension.value
        builder = builder.add_extension(value, critical=extension.critical)

    rebuilt = builder.sign(issuer.private_key, hashes.SHA256())
    try:
        issuer.cert.public_key().verify(
            rebuilt.signature, rebuilt.tbs_certificate_bytes,
            ec.ECDSA(rebuilt.signature_hash_algorithm))
        verifies = True
    except Exception:  # noqa: BLE001 - a False here invalidates the experiment
        verifies = False
    return rebuilt.public_bytes(serialization.Encoding.DER), verifies


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", default=str(HERE / "_masked_pathlen"))
    args = parser.parse_args()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)

    _, certs, cases = build_minimal()
    by_id = {case.case_id: case for case in cases}

    rows = []
    for case_id, child_label, issuer_label, h1 in CASES:
        case = by_id[case_id]
        anchor = certs[case.anchor].der
        labels = list(case.path)
        index = labels.index(child_label)
        child, issuer = certs[child_label], certs[issuer_label]

        original_aki = child.cert.extensions.get_extension_for_class(
            x509.AuthorityKeyIdentifier).value.key_identifier
        if original_aki is None:
            raise SystemExit(f"{case_id}: {child_label} has no AKI keyIdentifier")

        variants = {"baseline": None, "rebuilt-correct": original_aki,
                    "rebuilt-random": os.urandom(20)}
        for variant, key_id in variants.items():
            chain = [certs[label].der for label in labels]
            verifies = None
            if key_id is not None:
                der, verifies = rebuild(child, issuer, key_id)
                if not verifies:
                    raise SystemExit(
                        f"{case_id}/{variant}: rebuilt certificate does not verify "
                        "under its true issuer; the experiment is invalid")
                chain[index] = der
            verdict, detail = drv.run_cryptography(anchor, chain, VERIFY_TIME)
            rows.append({
                "case": case_id, "variant": variant, "h1": h1,
                "perturbed": child_label, "issuer": issuer_label,
                "verdict": verdict,
                "class": drv.classify_pyca(detail) if verdict == "REJECT" else "-",
                "signature_verifies": verifies,
                "detail": detail,
            })

    (out / "masked_pathlen.json").write_text(json.dumps({
        "verify_time": VERIFY_TIME.isoformat(),
        "env": drv.env_fingerprint(),
        "note": (
            "Only the perturbed certificate's AKI keyIdentifier changes between "
            "rebuilt-correct and rebuilt-random; the rebuilt certificate's "
            "signature verifies under its true issuer in every case."
        ),
        "rows": rows,
    }, indent=2), encoding="utf-8")
    (out / "masked_pathlen.tsv").write_text(
        "case\tvariant\tverdict\tclass\tsignature_verifies\tdetail\n"
        + "\n".join("\t".join([r["case"], r["variant"], r["verdict"], r["class"],
                               str(r["signature_verifies"]),
                               r["detail"].replace("\t", " ")]) for r in rows) + "\n",
        encoding="utf-8")

    print(f"{'case':<14} {'H1':<7} {'baseline':<18} {'rebuilt-correct':<18} "
          f"{'rebuilt-random':<20} sig?")
    print("-" * 92)
    for case_id, _child_label, _issuer, h1 in CASES:
        cells = {r["variant"]: r for r in rows if r["case"] == case_id}
        def cell(r):
            return "ACCEPT" if r["verdict"] == "ACCEPT" else f"{r['verdict']}({r['class']})"
        print(f"{case_id:<14} {h1:<7} {cell(cells['baseline']):<18} "
              f"{cell(cells['rebuilt-correct']):<18} "
              f"{cell(cells['rebuilt-random']):<20} "
              f"{cells['rebuilt-random']['signature_verifies']}")
    print(f"\nwritten to {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
