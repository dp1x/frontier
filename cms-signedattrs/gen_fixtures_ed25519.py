"""Ed25519 arm: same signedAttrs mutations, different OpenSSL verify path.

OpenSSL's CMS verification uses CMS_Attributes_Sign (DER SET OF, sorted) for
keys without a prehash (Ed25519/Ed448), but CMS_Attributes_Verify (received
order) for RSA. This arm tests whether the encoding tolerance changes.

Usage:
    python gen_fixtures_ed25519.py --out <evidence>/cms/fixtures-ed25519
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_fixtures as g  # noqa: E402


def run(cmd: list[str], cwd: Path) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    out = Path(args.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    for pattern in ("*.der", "*.tbs", "*.sig"):
        for stale in out.glob(pattern):
            stale.unlink()
    tmp = out / "_tmp"
    tmp.mkdir(exist_ok=True)

    key, cert = out / "key.pem", out / "cert.pem"
    content = out / "content.txt"
    content.write_bytes(b"hello cms")
    if not (key.exists() and cert.exists()):
        r = run(["openssl", "genpkey", "-algorithm", "ED25519", "-out", str(key)], out)
        if r.returncode != 0:
            print(r.stderr, file=sys.stderr)
            return 1
        r = run(
            [
                "openssl",
                "req",
                "-x509",
                "-new",
                "-key",
                str(key),
                "-out",
                str(cert),
                "-days",
                "2",
                "-subj",
                "/CN=CMS signedAttrs Ed25519 test",
                "-sha256",
            ],
            out,
        )
        if r.returncode != 0:
            print(r.stderr, file=sys.stderr)
            return 1

    baseline = out / "baseline.der"
    r = run(
        [
            "openssl",
            "cms",
            "-sign",
            "-in",
            str(content),
            "-signer",
            str(cert),
            "-inkey",
            str(key),
            "-outform",
            "DER",
            "-out",
            str(baseline),
            "-nodetach",
            "-md",
            "sha512",
        ],
        out,
    )
    if r.returncode != 0:
        print(r.stderr, file=sys.stderr)
        return 1
    r = run(
        [
            "openssl",
            "cms",
            "-verify",
            "-noverify",
            "-inform",
            "DER",
            "-in",
            str(baseline),
            "-out",
            str(out / "verify_baseline.out"),
        ],
        out,
    )
    if r.returncode != 0:
        print(r.stderr, file=sys.stderr)
        return 1

    data = baseline.read_bytes()
    root = g.parse(data)
    if g.encode(root, {}) != data:
        print("encoder is not byte-identical on the baseline", file=sys.stderr)
        return 1
    loc = g.locate(root)
    sa, sig = loc["signed_attrs"], loc["signature"]
    if len(sig.content) != 64:
        print("unexpected Ed25519 signature size", file=sys.stderr)
        return 1

    def tbs_for(mods: dict[int, dict]) -> bytes:
        enc = g.encode(sa, mods)
        return b"\x31" + enc[1:]

    base_tbs = tbs_for({})
    (out / "baseline.tbs").write_bytes(base_tbs)
    (out / "baseline.sig").write_bytes(sig.content)

    def sign_tbs(tbs: bytes, name: str) -> bytes:
        p, s = tmp / f"{name}.tbs", tmp / f"{name}.sig"
        p.write_bytes(tbs)
        rr = run(
            [
                "openssl",
                "pkeyutl",
                "-sign",
                "-rawin",
                "-inkey",
                str(key),
                "-in",
                str(p),
                "-out",
                str(s),
            ],
            out,
        )
        if rr.returncode != 0:
            raise RuntimeError(rr.stderr)
        return s.read_bytes()

    manifest: list[dict] = []

    def emit(
        name: str,
        mutation: str,
        mods: dict[int, dict],
        variant: str,
        signature_bytes: bytes | None = None,
    ) -> None:
        mods = dict(mods)
        if signature_bytes is not None:
            mods[id(sig)] = {"content": signature_bytes}
        blob = g.encode(root, mods)
        fname = f"{name}.{variant}.der"
        (out / fname).write_bytes(blob)
        tbs = tbs_for({k: v for k, v in mods.items() if k != id(sig)})
        (out / f"{name}.{variant}.tbs").write_bytes(tbs)
        (out / f"{name}.{variant}.sig").write_bytes(signature_bytes or sig.content)
        manifest.append(
            {
                "fixture": name,
                "variant": variant,
                "file": fname,
                "sha256": g.sha256(blob),
                "size": len(blob),
                "mutation": mutation,
                "note": "",
                "tbs_sha256": g.sha256(tbs),
                "signature_sha256": g.sha256(signature_bytes or sig.content),
                "signature_source": "resigned-over-mutated-signedattrs"
                if signature_bytes
                else "baseline",
            }
        )

    emit("baseline", "none (openssl cms -sign, Ed25519, -md sha512)", {}, "orig")

    rev_mods = {id(sa): {"children": list(reversed(g.path_children(sa)))}}
    emit("reverse_order", "signedAttrs attributes in reverse DER SET OF order", rev_mods, "orig")
    emit(
        "reverse_order",
        "signedAttrs attributes in reverse DER SET OF order",
        rev_mods,
        "resigned",
        sign_tbs(tbs_for(rev_mods), "reverse_order"),
    )

    indef_mods = {id(sa): {"style": "indefinite"}}
    emit("indef_signedattrs", "signedAttrs [0] with BER indefinite length", indef_mods, "orig")
    emit(
        "indef_signedattrs",
        "signedAttrs [0] with BER indefinite length",
        indef_mods,
        "resigned",
        sign_tbs(tbs_for(indef_mods), "indef_signedattrs"),
    )

    nonmin_mods = {id(sa): {"style": "nonminimal"}}
    emit(
        "nonminimal_signedattrs_len",
        "signedAttrs length with redundant zero octet",
        nonmin_mods,
        "orig",
    )
    emit(
        "nonminimal_signedattrs_len",
        "signedAttrs length with redundant zero octet",
        nonmin_mods,
        "resigned",
        sign_tbs(tbs_for(nonmin_mods), "nonminimal_signedattrs_len"),
    )

    md_attr = g.attrs_by_oid(sa)[g.OID_MD][0]
    dup_mods = {id(sa): {"children": g.path_children(sa) + [g.parse(data, md_attr.start)]}}
    emit("dup_md_same", "two identical messageDigest attributes", dup_mods, "orig")
    emit(
        "dup_md_same",
        "two identical messageDigest attributes",
        dup_mods,
        "resigned",
        sign_tbs(tbs_for(dup_mods), "dup_md_same"),
    )

    st_attr = g.attrs_by_oid(sa)[g.OID_SIGNING_TIME][0]
    old_time = st_attr.children[1].children[0].content
    mods = {id(st_attr.children[1].children[0]): {"content": b"25" + old_time[2:]}}
    emit("altered_signingtime", "signingTime year changed inside signedAttrs", mods, "orig")
    emit(
        "altered_signingtime",
        "signingTime year changed inside signedAttrs",
        mods,
        "resigned",
        sign_tbs(tbs_for(mods), "altered_signingtime"),
    )

    (out / "manifest.json").write_text(
        json.dumps(
            {
                "tbs_model": "0x31 || len || signedAttrs content (RFC 5652 5.4)",
                "baseline_sha256": g.sha256(data),
                "fixtures": manifest,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    print(json.dumps({"fixtures": len(manifest)}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
