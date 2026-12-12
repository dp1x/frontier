"""Generate CMS SignedData signedAttrs fixtures and non-DER mutations.

Baseline is produced by `openssl cms -sign` with a disposable self-signed
RSA key. Mutations are byte-level rewrites of the DER tree; each mutated
SignedAttrs is re-signed with the same key so that signature validity and
encoding conformance can be varied independently.

Usage:
    python gen_fixtures.py --out C:\\...\\evidence\\cms\\fixtures
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

OID_MD = bytes.fromhex("2a864886f70d010904")
OID_SIGNING_TIME = bytes.fromhex("2a864886f70d010905")
OID_CONTENT_TYPE = bytes.fromhex("2a864886f70d010903")


def sha256(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def run(cmd: list[str], cwd: Path) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)


class Tlv:
    __slots__ = (
        "start",
        "end",
        "tag_bytes",
        "content_start",
        "content_end",
        "children",
        "indefinite",
        "_data",
    )

    @property
    def tag(self) -> int:
        return self.tag_bytes[0]

    @property
    def content(self) -> bytes:
        return self._data[self.content_start : self.content_end]

    def __repr__(self) -> str:
        return f"Tlv(tag=0x{self.tag:02x}, {self.start}..{self.end})"


def parse(data: bytes, off: int = 0, _data: bytes | None = None) -> Tlv:
    data = _data if _data is not None else data
    node = Tlv()
    node._data = data  # type: ignore[attr-defined]
    node.start = off
    first = data[off]
    off += 1
    if first & 0x1F == 0x1F:
        while data[off] & 0x80:
            off += 1
        off += 1
    node.tag_bytes = data[node.start : off]
    lb = data[off]
    off += 1
    node.indefinite = lb == 0x80
    node.children = [] if first & 0x20 else None
    if node.indefinite:
        node.content_start = off
        while data[off : off + 2] != b"\x00\x00":
            child = parse(data, off, _data=data)
            node.children.append(child)  # type: ignore[union-attr]
            off = child.end
        node.content_end = off
        node.end = off + 2
    else:
        if lb < 0x80:
            length = lb
        else:
            k = lb & 0x7F
            length = int.from_bytes(data[off : off + k], "big")
            off += k
        node.content_start = off
        node.content_end = off + length
        node.end = node.content_end
        if node.children is not None:
            while off < node.content_end:
                child = parse(data, off, _data=data)
                node.children.append(child)  # type: ignore[union-attr]
                off = child.end
    return node


def _len(n: int) -> bytes:
    if n < 0x80:
        return bytes([n])
    k = (n.bit_length() + 7) // 8
    return bytes([0x80 | k]) + n.to_bytes(k, "big")


def _len_nonminimal(n: int) -> bytes:
    if n < 0x80:
        return bytes([0x81, n])
    k = (n.bit_length() + 7) // 8
    return bytes([0x80 | (k + 1)]) + b"\x00" + n.to_bytes(k, "big")


def encode(node: Tlv, mods: dict[int, dict]) -> bytes:
    """Re-encode a parsed tree. mods[id(node)] may set:
    content=<bytes>, children=<list>, style='minimal'|'nonminimal'|'indefinite'.
    """
    mod = mods.get(id(node), {})
    if "content" in mod:
        content = mod["content"]
    elif node.children is not None:
        kids = mod.get("children", node.children)
        content = b"".join(encode(k, mods) for k in kids)
    else:
        content = node.content
    style = mod.get("style", "minimal")
    if style == "indefinite":
        return node.tag_bytes + b"\x80" + content + b"\x00\x00"
    if style == "nonminimal":
        return node.tag_bytes + _len_nonminimal(len(content)) + content
    return node.tag_bytes + _len(len(content)) + content


def attr_type(attr: Tlv) -> bytes:
    assert attr.tag == 0x30
    oid = attr.children[0]
    assert oid.tag == 0x06
    return oid.content


def path_children(node: Tlv) -> list[Tlv]:
    assert node.children is not None
    return node.children


def locate(root: Tlv) -> dict[str, Tlv]:
    ci = path_children(root)
    signed_data = path_children(ci[1])[0]
    sd = path_children(signed_data)
    digest_algs, encap = sd[1], sd[2]
    signer_infos = sd[-1]
    si = path_children(signer_infos)[0]
    si_children = path_children(si)
    signed_attrs = next(c for c in si_children if c.tag == 0xA0)
    sig_index = next(i for i, c in enumerate(si_children) if c.tag == 0x04)
    signature = si_children[sig_index]
    encap_children = path_children(encap)
    econtent_octets = path_children(encap_children[1])[0]
    return {
        "content_info": root,
        "signed_data": signed_data,
        "digest_algorithms": digest_algs,
        "encap": encap,
        "econtent_octets": econtent_octets,
        "signer_infos": signer_infos,
        "signer_info": si,
        "signed_attrs": signed_attrs,
        "signature": signature,
    }


def attrs_by_oid(sa: Tlv) -> dict[bytes, list[Tlv]]:
    out: dict[bytes, list[Tlv]] = {}
    for a in path_children(sa):
        out.setdefault(attr_type(a), []).append(a)
    return out


def make_attr(template: dict, digest: bytes) -> bytes:
    """Build a messageDigest Attribute with the given OCTET STRING value."""
    oid = template["oid"]
    # Attribute ::= SEQUENCE { OID, SET OF OCTET STRING }
    inner = b"\x04" + _len(len(digest)) + digest
    value = b"\x31" + _len(len(inner)) + inner
    body = b"\x06" + _len(len(oid)) + oid + value
    return b"\x30" + _len(len(body)) + body


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    out = Path(args.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    for pattern in ("*.der", "*.tbs", "*.sig", "*.sig.new"):
        for stale in out.glob(pattern):
            stale.unlink()
    tmpdir = out / "_tmp"
    tmpdir.mkdir(exist_ok=True)

    key, cert = out / "key.pem", out / "cert.pem"
    content = out / "content.txt"
    content.write_bytes(b"hello cms")
    if not (key.exists() and cert.exists()):
        r = run(
            [
                "openssl",
                "req",
                "-x509",
                "-newkey",
                "rsa:2048",
                "-nodes",
                "-keyout",
                str(key),
                "-out",
                str(cert),
                "-days",
                "2",
                "-subj",
                "/CN=CMS signedAttrs test/O=Frontier",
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
    root = parse(data)
    if encode(root, {}) != data:
        print("encoder is not byte-identical on the baseline", file=sys.stderr)
        return 1
    loc = locate(root)
    sa = loc["signed_attrs"]
    sig = loc["signature"]
    if len(sig.content) != 256:
        print("unexpected RSA signature size", file=sys.stderr)
        return 1

    # TBS model from RFC 5652 5.4: EXPLICIT SET OF tag replaces IMPLICIT [0].
    def tbs_for(mods: dict[int, dict]) -> bytes:
        enc = encode(sa, mods)
        return b"\x31" + enc[1:]

    base_tbs = tbs_for({})
    if (out / "baseline.tbs").exists():
        (out / "baseline.tbs").unlink()
    (out / "baseline.tbs").write_bytes(base_tbs)

    # Independent check of the TBS model with the public key.
    pub = out / "pub.pem"
    run(["openssl", "x509", "-in", str(cert), "-pubkey", "-noout", "-out", str(pub)], out)
    (out / "baseline.sig").write_bytes(sig.content)
    r = run(
        [
            "openssl",
            "dgst",
            "-sha256",
            "-verify",
            str(pub),
            "-signature",
            str(out / "baseline.sig"),
            str(out / "baseline.tbs"),
        ],
        out,
    )
    tbs_model_ok = r.returncode == 0 and "Verified OK" in r.stdout

    def sign_tbs(tbs: bytes, name: str) -> bytes:
        p = tmpdir / f"{name}.tbs"
        s = tmpdir / f"{name}.sig"
        p.write_bytes(tbs)
        rr = run(["openssl", "dgst", "-sha256", "-sign", str(key), "-out", str(s), str(p)], out)
        if rr.returncode != 0:
            raise RuntimeError(rr.stderr)
        return s.read_bytes()

    md_attr = attrs_by_oid(sa)[OID_MD][0]
    st_attr = attrs_by_oid(sa)[OID_SIGNING_TIME][0]
    md_template = {"oid": OID_MD}
    digest_hello = hashlib.sha256(b"hello cms").digest()

    manifest: list[dict] = []

    def emit(
        name: str,
        mutation: str,
        mods: dict[int, dict],
        variant: str,
        signature_bytes: bytes | None = None,
        note: str = "",
    ) -> None:
        mods = dict(mods)
        if signature_bytes is not None:
            mods[id(sig)] = {"content": signature_bytes}
        blob = encode(root, mods)
        fname = f"{name}.{variant}.der"
        (out / fname).write_bytes(blob)
        tbs = tbs_for({k: v for k, v in mods.items() if k != id(sig)})
        (out / f"{name}.{variant}.tbs").write_bytes(tbs)
        (out / f"{name}.{variant}.sig").write_bytes(
            signature_bytes if signature_bytes else sig.content
        )
        manifest.append(
            {
                "fixture": name,
                "variant": variant,
                "file": fname,
                "sha256": sha256(blob),
                "size": len(blob),
                "mutation": mutation,
                "note": note,
                "tbs_sha256": sha256(tbs),
                "signature_sha256": sha256(signature_bytes if signature_bytes else sig.content),
                "signature_source": (
                    "resigned-over-mutated-signedattrs" if signature_bytes else "baseline"
                ),
            }
        )

    # 0. control
    emit("baseline", "none (openssl cms -sign output)", {}, "orig", note="control")

    # 1. reverse SET OF order (DER X.690 11.6 violation, still BER)
    rev_children = list(reversed(path_children(sa)))
    rev_mods = {id(sa): {"children": rev_children}}
    emit("reverse_order", "signedAttrs attributes in reverse DER SET OF order", rev_mods, "orig")
    emit(
        "reverse_order",
        "signedAttrs attributes in reverse DER SET OF order",
        rev_mods,
        "resigned",
        sign_tbs(tbs_for(rev_mods), "reverse_order"),
    )

    # 2. BER indefinite length on the signedAttrs field
    indef_mods = {id(sa): {"style": "indefinite"}}
    emit(
        "indef_signedattrs",
        "signedAttrs [0] encoded with BER indefinite length",
        indef_mods,
        "orig",
    )
    emit(
        "indef_signedattrs",
        "signedAttrs [0] encoded with BER indefinite length",
        indef_mods,
        "resigned",
        sign_tbs(tbs_for(indef_mods), "indef_signedattrs"),
    )

    # 3. non-minimal definite length on the signedAttrs field
    nonmin_mods = {id(sa): {"style": "nonminimal"}}
    emit(
        "nonminimal_signedattrs_len",
        "signedAttrs length in long form with one redundant leading zero octet",
        nonmin_mods,
        "orig",
    )
    emit(
        "nonminimal_signedattrs_len",
        "signedAttrs length in long form with one redundant leading zero octet",
        nonmin_mods,
        "resigned",
        sign_tbs(tbs_for(nonmin_mods), "nonminimal_signedattrs_len"),
    )

    # 4. duplicate messageDigest attribute, identical value
    dup_mods = {id(sa): {"children": path_children(sa) + [parse(data, md_attr.start)]}}
    emit("dup_md_same", "two identical messageDigest attributes", dup_mods, "orig")
    emit(
        "dup_md_same",
        "two identical messageDigest attributes",
        dup_mods,
        "resigned",
        sign_tbs(tbs_for(dup_mods), "dup_md_same"),
    )

    # 5/6. duplicate messageDigest with conflicting values; one matches content.
    # Attribute encodings differ only in the 32 digest octets, so DER SET OF
    # order is decided by those octets.
    def find_nonce(want_greater: bool) -> tuple[str, bytes]:
        i = 0
        while True:
            candidate = f"evil-{i}".encode()
            d = hashlib.sha256(candidate).digest()
            if (d > digest_hello) == want_greater:
                return candidate.decode(), d
            i += 1

    for tag, greater in (("dup_md_match_first", True), ("dup_md_match_second", False)):
        evil_text, evil_digest = find_nonce(greater)
        evil_bytes = make_attr(md_template, evil_digest)
        evil_node = parse(evil_bytes)
        kids = path_children(sa) + [evil_node]

        # DER SET OF order: compare full encodings, pad shorter at end.
        def der_key(n: Tlv) -> bytes:
            enc = encode(n, {})
            return enc + b"\x00" * (64 - len(enc))

        kids = sorted(kids, key=der_key)
        mods = {id(sa): {"children": kids}}
        emit(
            tag,
            f"two messageDigest attributes, conflicting values; "
            f"content digest matches the {'first' if greater else 'second'}; "
            f"other value = sha256({evil_text})",
            mods,
            "orig",
            note=f"evil_text={evil_text}",
        )
        emit(
            tag,
            f"two messageDigest attributes, conflicting values; "
            f"content digest matches the {'first' if greater else 'second'}; "
            f"other value = sha256({evil_text})",
            mods,
            "resigned",
            sign_tbs(tbs_for(mods), tag),
            note=f"evil_text={evil_text}",
        )

    # 7/8. one messageDigest attribute with two AttributeValues (RFC 5652 11.2)
    md_set = path_children(md_attr)[1]
    octet = path_children(md_set)[0]
    for tag, evil_first in (
        ("md_two_values_first_match", False),
        ("md_two_values_second_match", True),
    ):
        evil_text, evil_digest = find_nonce(True)
        evil_octet = b"\x04" + _len(len(evil_digest)) + evil_digest
        good_octet = b"\x04" + _len(len(octet.content)) + octet.content
        values = [evil_octet, good_octet] if evil_first else [good_octet, evil_octet]
        content = b"".join(values)
        body = b"\x06" + _len(len(OID_MD)) + OID_MD + b"\x31" + _len(len(content)) + content
        attr_bytes = b"\x30" + _len(len(body)) + body
        attr_node = parse(attr_bytes)
        # Replace the original messageDigest attribute with the two-valued one,
        # keeping DER SET OF order among the other attributes.
        kids = [attr_node if a is md_attr else a for a in path_children(sa)]
        kids = sorted(kids, key=lambda n: encode(n, {}) + b"\x00" * (64 - len(encode(n, {}))))
        mods = {id(sa): {"children": kids}}
        emit(
            tag,
            "one messageDigest attribute carrying two OCTET STRING values; "
            f"matching value is {'second' if evil_first else 'first'}",
            mods,
            "resigned",
            sign_tbs(tbs_for(mods), tag),
            note=f"evil_text={evil_text}",
        )

    # 9. BER indefinite length on the outer SignedData SEQUENCE
    indef_outer = {id(loc["signed_data"]): {"style": "indefinite"}}
    emit(
        "indef_outer", "SignedData SEQUENCE encoded with BER indefinite length", indef_outer, "orig"
    )

    # 10. trailing bytes after the ContentInfo
    trailing = encode(root, {}) + bytes.fromhex("deadbeef")
    fname = "trailing_bytes.orig.der"
    (out / fname).write_bytes(trailing)
    (out / "trailing_bytes.orig.tbs").write_bytes(base_tbs)
    (out / "trailing_bytes.orig.sig").write_bytes(sig.content)
    manifest.append(
        {
            "fixture": "trailing_bytes",
            "variant": "orig",
            "file": fname,
            "sha256": sha256(trailing),
            "size": len(trailing),
            "mutation": "four trailing octets (de ad be ef) after ContentInfo",
            "note": "",
            "tbs_sha256": sha256(base_tbs),
            "signature_sha256": sha256(sig.content),
            "signature_source": "baseline",
        }
    )

    # 11. altered encapsulated content, signedAttrs untouched
    altered = b"hello cmx"
    assert len(altered) == len(loc["econtent_octets"].content)
    mods = {id(loc["econtent_octets"]): {"content": altered}}
    emit("altered_econtent", "one eContent octet changed; signedAttrs untouched", mods, "orig")

    # 12. altered signature-covered byte (signingTime), original signature
    old_time = st_attr.children[1].children[0].content  # SET -> UTCTime
    new_time = b"25" + old_time[2:]
    mods = {id(st_attr.children[1].children[0]): {"content": new_time}}
    emit("altered_signingtime", "signingTime year changed inside signedAttrs", mods, "orig")
    emit(
        "altered_signingtime",
        "signingTime year changed inside signedAttrs",
        mods,
        "resigned",
        sign_tbs(tbs_for(mods), "altered_signingtime"),
    )

    # 13. wrong messageDigest value, re-signed (negative control for 5.6 check)
    wrong_digest = hashlib.sha256(b"not the content").digest()
    mods = {id(octet): {"content": wrong_digest}}
    emit(
        "md_altered_resigned",
        "messageDigest value replaced, signature recomputed; content unchanged",
        mods,
        "resigned",
        sign_tbs(tbs_for(mods), "md_altered_resigned"),
    )

    # 14. content and messageDigest both updated, re-signed (positive control)
    new_digest = hashlib.sha256(altered).digest()
    new_md_value = b"\x04" + _len(len(new_digest)) + new_digest
    mods = {
        id(loc["econtent_octets"]): {"content": altered},
        id(octet): {"content": new_md_value[2:]},
    }
    emit(
        "content_and_md_updated_resigned",
        "eContent and messageDigest both updated, signature recomputed",
        mods,
        "resigned",
        sign_tbs(tbs_for(mods), "content_and_md_updated"),
    )

    (out / "manifest.json").write_text(
        json.dumps(
            {
                "tbs_model": "0x31 || len || signedAttrs content (RFC 5652 5.4)",
                "tbs_model_verified_with_public_key": tbs_model_ok,
                "baseline_sha256": sha256(data),
                "fixtures": manifest,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )

    print(json.dumps({"tbs_model_ok": tbs_model_ok, "fixtures": len(manifest)}, indent=2))
    return 0 if tbs_model_ok else 2


if __name__ == "__main__":
    raise SystemExit(main())
