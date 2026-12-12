"""Verify each CMS signedAttrs fixture with OpenSSL and inspect it with asn1crypto.

OpenSSL is run in three modes per fixture:
  full              : openssl cms -verify -noverify
  no_attr_verify    : + -no_attr_verify    (skips the signature over signedAttrs)
  no_content_verify : + -no_content_verify (skips the messageDigest/content check)

Also re-verifies the signature over the recorded TBS bytes with the
`cryptography` package (RSA PKCS#1 v1.5/SHA-256 or Ed25519), and records how
asn1crypto parses and re-encodes the received signedAttrs.

Usage:
    python run_matrix.py --fixtures <evidence>/cms/fixtures \
        --out <evidence>/cms/results
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

from asn1crypto import cms
from cryptography import x509
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ed25519, padding


def sha256(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def openssl_verify(fixture: Path, outdir: Path, mode: str) -> dict:
    outfile = outdir / f"{fixture.stem}.{mode}.out"
    if outfile.exists():
        outfile.unlink()
    cmd = [
        "openssl",
        "cms",
        "-verify",
        "-noverify",
        "-inform",
        "DER",
        "-in",
        str(fixture),
        "-out",
        str(outfile),
    ]
    if mode == "no_attr_verify":
        cmd.append("-no_attr_verify")
    elif mode == "no_content_verify":
        cmd.append("-no_content_verify")
    r = subprocess.run(cmd, capture_output=True, text=True)
    payload = outfile.read_bytes() if outfile.exists() else b""
    return {
        "status": "ACCEPT" if r.returncode == 0 else "REJECT",
        "rc": r.returncode,
        "stderr": (r.stderr or "").strip()[:400],
        "stdout": (r.stdout or "").strip()[:200],
        "out_hex": payload.hex() if len(payload) <= 64 else payload[:64].hex(),
        "out_size": len(payload),
    }


def inspect_asn1(data: bytes, baseline_tbs: bytes) -> dict:
    info: dict = {}
    try:
        ci = cms.ContentInfo.load(data, strict=True)
        sd = ci["content"]
        si = sd["signer_infos"][0]
        attrs = si["signed_attrs"]
        info["parse"] = "OK"
        info["attr_order"] = [a["type"].native for a in attrs]
        md = [a["values"][0].native.hex() for a in attrs if a["type"].native == "message_digest"]
        info["message_digest_values"] = md
        info["message_digest_value_counts"] = [
            len(a["values"]) for a in attrs if a["type"].native == "message_digest"
        ]
        raw = attrs.dump()
        info["dump_matches_received"] = (b"\x31" + raw[1:]) == baseline_tbs
        info["dump_sha256"] = sha256(raw)
        reenc = b"\x31" + attrs.dump(force=True)[1:]
        info["reencoded_sha256"] = sha256(reenc)
        info["reencoded_equals_baseline"] = reenc == baseline_tbs
        info["econtent"] = sd["encap_content_info"]["content"].native.decode("latin1")
    except Exception as exc:  # noqa: BLE001 - parse outcome is the result
        info["parse"] = f"ERROR: {type(exc).__name__}: {exc}"
    return info


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--fixtures", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    fx = Path(args.fixtures).resolve()
    out = Path(args.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    (out / "openssl_out").mkdir(exist_ok=True)

    manifest = json.loads((fx / "manifest.json").read_text(encoding="utf-8"))
    baseline_tbs = (fx / "baseline.tbs").read_bytes()
    cert = x509.load_pem_x509_certificate((fx / "cert.pem").read_bytes())
    pub = cert.public_key()

    rows = []
    for entry in manifest["fixtures"]:
        der = fx / entry["file"]
        data = der.read_bytes()
        stem = der.name[:-4]
        tbs = (fx / f"{stem}.tbs").read_bytes()
        sig = (fx / f"{stem}.sig").read_bytes()
        try:
            if isinstance(pub, ed25519.Ed25519PublicKey):
                pub.verify(sig, tbs)
            else:
                pub.verify(sig, tbs, padding.PKCS1v15(), hashes.SHA256())
            sig_ok = True
        except Exception:  # noqa: BLE001 - verification outcome is the result
            sig_ok = False
        row = {
            **entry,
            "tbs_sha256_actual": sha256(tbs),
            "sig_over_tbs": sig_ok,
            "openssl": {
                m: openssl_verify(der, out / "openssl_out", m)
                for m in ("full", "no_attr_verify", "no_content_verify")
            },
            "asn1crypto": inspect_asn1(data, baseline_tbs),
        }
        rows.append(row)

    (out / "results.json").write_text(
        json.dumps({"fixtures": rows}, indent=2) + "\n", encoding="utf-8"
    )

    cols = [
        "fixture",
        "variant",
        "mutation",
        "sha256",
        "sig_over_tbs",
        "asn1crypto_parse",
        "attr_order",
        "md_values",
        "md_value_counts",
        "reencoded_equals_baseline",
        "openssl_full",
        "openssl_no_attr_verify",
        "openssl_no_content_verify",
        "full_stderr",
    ]
    lines = ["\t".join(cols)]
    for r in rows:
        a = r["asn1crypto"]
        cells = [
            r["fixture"],
            r["variant"],
            r["mutation"],
            r["sha256"],
            str(r["sig_over_tbs"]),
            a.get("parse", ""),
            ",".join(a.get("attr_order", [])) if a.get("parse") == "OK" else "",
            ",".join(a.get("message_digest_values", [])) if a.get("parse") == "OK" else "",
            ",".join(str(n) for n in a.get("message_digest_value_counts", [])),
            str(a.get("reencoded_equals_baseline", "")),
            r["openssl"]["full"]["status"],
            r["openssl"]["no_attr_verify"]["status"],
            r["openssl"]["no_content_verify"]["status"],
            r["openssl"]["full"]["stderr"].replace("\t", " ").replace("\n", " | "),
        ]
        lines.append("\t".join(cells))
    (out / "matrix.tsv").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main())
