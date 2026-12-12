"""Generate COSE_Sign1 fixtures that carry duplicate header labels.

Every fixture is a complete COSE_Sign1 (tag 18) signed with the RFC 8032
§7.1 Ed25519 test key, so a verifier's accept/reject decision can only be
about header handling, never about a missing or invalid signature.

The protected header is assembled from raw CBOR, not from a Python dict:
a dict cannot hold the same label twice, and the point of the corpus is to
transmit maps that do.

Signature basis.  RFC 9052 §4.4 puts the *received* protected bstr bytes in
the Sig_structure.  Fixtures in the ``rebinding`` group deliberately sign a
different protected encoding than the one transmitted, to test whether a
verifier that re-encodes the header can be rebound to a signature it was
never given.

Output: vectors/fixtures.jsonl, one JSON object per fixture.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

sys.path.insert(0, str(Path(__file__).parent))
import raw_cbor as cbor

# RFC 8032 §7.1, TEST 1 (empty message): the seed and the public key it
# derives.  The public key is re-derived below and asserted, so this is a
# checked constant, not a remembered one.
ED25519_SEED = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
ED25519_PUB_EXPECTED = bytes.fromhex(
    "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
)

ALG_ES256 = -7
ALG_EDDSA = -8


def _pub_from_seed(seed: bytes) -> bytes:
    key = Ed25519PrivateKey.from_private_bytes(seed)
    return key.public_key().public_bytes(
        encoding=serialization.Encoding.Raw, format=serialization.PublicFormat.Raw
    )


def _sig_structure(protected_content: bytes, payload: bytes) -> bytes:
    """Sig_structure for COSE_Sign1 (RFC 9052 §4.4), external_aad = h''."""
    return cbor.array(
        [
            cbor.tstr("Signature1"),
            cbor.bstr(protected_content),
            cbor.bstr(b""),
            cbor.bstr(payload),
        ]
    )


def _entries(pairs: list[tuple[bytes, bytes]]) -> list[list[str]]:
    """Render encoded key/value fragments as (label, value) strings."""
    rendered = []
    for key, value in pairs:
        rendered.append([cbor.parse(key).render(), cbor.parse(value).render()])
    return rendered


def _prot(raw: bytes | None = None, pairs: list[tuple[bytes, bytes]] | None = None):
    return {"raw": raw, "pairs": pairs}


def fixture_table() -> list[dict]:
    """The corpus.  Groups follow the mission brief."""
    i1, i4 = cbor.int_(1), cbor.int_(4)
    a_eddsa, a_es256 = cbor.int_(ALG_EDDSA), cbor.int_(ALG_ES256)
    kid1, kid2 = cbor.bstr(b"\x01"), cbor.bstr(b"\x02")
    empty_map = cbor.map_pairs([])

    return [
        # ---- controls: unique labels, the shapes every library must accept
        dict(fixture_id="C1", group="control",
             description="unique alg (int 1) in protected only",
             protected=_prot(pairs=[(i1, a_eddsa)]), unprotected=_prot(pairs=[]),
             payload=b"c1-unique-protected-alg"),
        dict(fixture_id="C2", group="control",
             description="unique alg + unique kid in protected",
             protected=_prot(pairs=[(i1, a_eddsa), (i4, kid1)]), unprotected=_prot(pairs=[]),
             payload=b"c2-unique-protected-alg-kid"),
        dict(fixture_id="C3", group="control",
             description="unique alg protected, unique kid unprotected",
             protected=_prot(pairs=[(i1, a_eddsa)]), unprotected=_prot(pairs=[(i4, kid1)]),
             payload=b"c3-split-buckets"),
        dict(fixture_id="C4", group="control",
             description="alg only in unprotected, protected empty bstr",
             protected=_prot(raw=b""), unprotected=_prot(pairs=[(i1, a_eddsa)]),
             payload=b"c4-unprotected-alg"),
        dict(fixture_id="C5", group="control",
             description="protected is the empty map a0, signature over a0 "
                         "(RFC 9052 §3 requires recipients to accept a0)",
             protected=_prot(raw=empty_map), unprotected=_prot(pairs=[(i1, a_eddsa)]),
             payload=b"c5-empty-map-a0"),

        # ---- duplicate label in a single map
        dict(fixture_id="D1", group="duplicate",
             description="label 1 twice in protected, identical values",
             protected=_prot(pairs=[(i1, a_eddsa), (i1, a_eddsa)]), unprotected=_prot(pairs=[]),
             payload=b"d1-dup-alg-same"),
        dict(fixture_id="D2", group="duplicate",
             description="label 1 twice in protected, conflicting; last value is EdDSA",
             protected=_prot(pairs=[(i1, a_es256), (i1, a_eddsa)]), unprotected=_prot(pairs=[]),
             payload=b"d2-dup-alg-conflict-last-eddsa"),
        dict(fixture_id="D3", group="duplicate",
             description="label 1 twice in protected, conflicting; last value is ES256",
             protected=_prot(pairs=[(i1, a_eddsa), (i1, a_es256)]), unprotected=_prot(pairs=[]),
             payload=b"d3-dup-alg-conflict-last-es256"),
        dict(fixture_id="D4", group="duplicate",
             description="label 4 (kid) twice in protected",
             protected=_prot(pairs=[(i1, a_eddsa), (i4, kid1), (i4, kid2)]),
             unprotected=_prot(pairs=[]), payload=b"d4-dup-kid-protected"),
        dict(fixture_id="D5", group="duplicate",
             description="label 1 twice in protected, second key encoded non-minimally "
                         "(0x1801), so encoded bytes differ while the label value repeats",
             protected=_prot(pairs=[(i1, a_es256), (cbor.raw_int(1, 1), a_eddsa)]),
             unprotected=_prot(pairs=[]), payload=b"d5-dup-alg-nonminimal-key"),
        dict(fixture_id="D6", group="duplicate",
             description="label 1 twice in the unprotected map, protected empty bstr",
             protected=_prot(raw=b""),
             unprotected=_prot(pairs=[(i1, a_eddsa), (i1, a_eddsa)]),
             payload=b"d6-dup-alg-unprotected"),
        dict(fixture_id="D7", group="duplicate",
             description="label 4 twice in the unprotected map",
             protected=_prot(pairs=[(i1, a_eddsa)]),
             unprotected=_prot(pairs=[(i4, kid1), (i4, kid2)]),
             payload=b"d7-dup-kid-unprotected"),

        # ---- int label vs tstr label (different labels; same semantic parameter)
        dict(fixture_id="A1", group="alias",
             description="int 1 and tstr \"alg\" in the same protected map, same value",
             protected=_prot(pairs=[(i1, a_eddsa), (cbor.tstr("alg"), a_eddsa)]),
             unprotected=_prot(pairs=[]), payload=b"a1-int-and-tstr-alg-same"),
        dict(fixture_id="A2", group="alias",
             description="int 1 says ES256, tstr \"alg\" says EdDSA; different labels, "
                         "same semantic parameter",
             protected=_prot(pairs=[(i1, a_es256), (cbor.tstr("alg"), a_eddsa)]),
             unprotected=_prot(pairs=[]), payload=b"a2-int-es256-tstr-eddsa"),
        dict(fixture_id="A3", group="alias",
             description="tstr \"alg\" only, no int label 1",
             protected=_prot(pairs=[(cbor.tstr("alg"), a_eddsa)]), unprotected=_prot(pairs=[]),
             payload=b"a3-tstr-alg-only"),

        # ---- same label in both buckets
        dict(fixture_id="X1", group="cross_bucket",
             description="label 1 in both buckets with the same value",
             protected=_prot(pairs=[(i1, a_eddsa)]), unprotected=_prot(pairs=[(i1, a_eddsa)]),
             payload=b"x1-alg-both-buckets-same"),
        dict(fixture_id="X2", group="cross_bucket",
             description="label 1 in both buckets with conflicting values",
             protected=_prot(pairs=[(i1, a_eddsa)]), unprotected=_prot(pairs=[(i1, a_es256)]),
             payload=b"x2-alg-both-buckets-conflict"),
        dict(fixture_id="X3", group="cross_bucket",
             description="label 4 (kid) in both buckets, same value",
             protected=_prot(pairs=[(i1, a_eddsa), (i4, kid1)]),
             unprotected=_prot(pairs=[(i4, kid1)]), payload=b"x3-kid-both-buckets"),
        dict(fixture_id="X4", group="cross_bucket",
             description="label 4 in both buckets with different values, alg only unprotected",
             protected=_prot(pairs=[(i4, kid1)]),
             unprotected=_prot(pairs=[(i1, a_eddsa), (i4, kid2)]),
             payload=b"x4-kid-cross-alg-unprotected"),

        # ---- signature over a different protected encoding than transmitted
        dict(fixture_id="B1", group="rebinding",
             description="transmitted protected has label 1 twice; signature is over the "
                         "de-duplicated map {1: -8}",
             protected=_prot(pairs=[(i1, a_eddsa), (i1, a_eddsa)]), unprotected=_prot(pairs=[]),
             payload=b"b1-dup-transmitted-signed-dedup",
             sig_protected=cbor.map_pairs([(i1, a_eddsa)])),
        dict(fixture_id="B2", group="rebinding",
             description="transmitted protected repeats label 1 via a non-minimal key; "
                         "signature is over the canonical map {1: -8}",
             protected=_prot(pairs=[(i1, a_eddsa), (cbor.raw_int(1, 1), a_eddsa)]),
             unprotected=_prot(pairs=[]), payload=b"b2-nonminimal-dup-signed-canonical",
             sig_protected=cbor.map_pairs([(i1, a_eddsa)])),
        dict(fixture_id="B3", group="rebinding",
             description="transmitted protected is the empty map a0; signature is over "
                         "the zero-length protected bstr h''",
             protected=_prot(raw=empty_map), unprotected=_prot(pairs=[(i1, a_eddsa)]),
             payload=b"b3-empty-map-signed-empty-bstr", sig_protected=b""),

        # ---- malformed encodings
        dict(fixture_id="M1", group="malformed",
             description="protected bstr contains the integer 1, not a map",
             protected=_prot(raw=cbor.int_(1)), unprotected=_prot(pairs=[]),
             payload=b"m1-protected-not-map"),
        dict(fixture_id="M2", group="malformed",
             description="protected bstr declares a 2-entry map but is truncated",
             protected=_prot(raw=bytes.fromhex("a20126")), unprotected=_prot(pairs=[]),
             payload=b"m2-protected-truncated-map"),
        dict(fixture_id="M3", group="malformed",
             description="protected map uses a bstr label (RFC 9052 §1.5 allows int/tstr only)",
             protected=_prot(pairs=[(cbor.bstr(b"\x01"), a_eddsa)]), unprotected=_prot(pairs=[]),
             payload=b"m3-bstr-label"),
        dict(fixture_id="M4", group="malformed",
             description="label 1 twice; last value is an unregistered algorithm id",
             protected=_prot(pairs=[(i1, a_eddsa), (i1, cbor.int_(9999))]),
             unprotected=_prot(pairs=[]), payload=b"m4-dup-last-unregistered"),
        dict(fixture_id="M5", group="malformed",
             description="label 1 twice; last value is a tstr that is not an algorithm name",
             protected=_prot(pairs=[(i1, a_eddsa), (i1, cbor.tstr("not-an-alg"))]),
             unprotected=_prot(pairs=[]), payload=b"m5-dup-last-wrong-type"),
        dict(fixture_id="M6", group="malformed",
             description="label 4 twice; last value is an integer, not a bstr",
             protected=_prot(pairs=[(i1, a_eddsa), (i4, kid1), (i4, cbor.int_(7))]),
             unprotected=_prot(pairs=[]), payload=b"m6-dup-kid-not-bstr"),
        dict(fixture_id="M7", group="malformed",
             description="label 1 twice; the first value is an unregistered algorithm id and "
                         "the last is valid, so a decoder that collapses the map never sees "
                         "the invalid entry",
             protected=_prot(pairs=[(i1, cbor.int_(9999)), (i1, a_eddsa)]),
             unprotected=_prot(pairs=[]), payload=b"m7-dup-invalid-first"),

        # ---- twins: same invalid value, no duplicate.  Used only to attribute
        # a rejection to the duplicate rather than to the invalid value.
        dict(fixture_id="M4t", group="malformed_twin", twin_of="M4",
             description="control for M4: unregistered algorithm id, single entry",
             protected=_prot(pairs=[(i1, cbor.int_(9999))]), unprotected=_prot(pairs=[]),
             payload=b"m4t-unregistered-alg"),
        dict(fixture_id="M5t", group="malformed_twin", twin_of="M5",
             description="control for M5: tstr algorithm value, single entry",
             protected=_prot(pairs=[(i1, cbor.tstr("not-an-alg"))]), unprotected=_prot(pairs=[]),
             payload=b"m5t-tstr-alg"),
        dict(fixture_id="M6t", group="malformed_twin", twin_of="M6",
             description="control for M6: kid is an integer, single entry",
             protected=_prot(pairs=[(i1, a_eddsa), (i4, cbor.int_(7))]),
             unprotected=_prot(pairs=[]), payload=b"m6t-kid-not-bstr"),
    ]


def build(spec: dict, signer: Ed25519PrivateKey) -> dict:
    prot_pairs = spec["protected"]["pairs"]
    prot_raw = spec["protected"]["raw"]
    if prot_raw is None:
        prot_raw = cbor.map_pairs(prot_pairs)
    unprot_pairs = spec["unprotected"]["pairs"]
    unprot_raw = spec["unprotected"]["raw"]
    if unprot_raw is None:
        unprot_raw = cbor.map_pairs(unprot_pairs)

    payload = spec["payload"]
    sig_protected = spec.get("sig_protected")
    basis = "raw"
    if sig_protected is None:
        sig_protected = prot_raw
    elif sig_protected == b"" and prot_raw == b"\xa0":
        basis = "empty_bstr_for_empty_map"
    else:
        basis = "de_duplicated"

    tbs = _sig_structure(sig_protected, payload)
    signature = signer.sign(tbs)

    message = cbor.tag(
        18,
        cbor.array([cbor.bstr(prot_raw), unprot_raw, cbor.bstr(payload), cbor.bstr(signature)]),
    )

    return {
        "fixture_id": spec["fixture_id"],
        "group": spec["group"],
        "description": spec["description"],
        "twin_of": spec.get("twin_of", ""),
        "protected_raw_hex": prot_raw.hex(),
        "protected_kind": _protected_kind(prot_raw),
        "protected_entries": _entries(prot_pairs) if prot_pairs else [],
        "unprotected_raw_hex": unprot_raw.hex(),
        "unprotected_entries": _entries(unprot_pairs) if unprot_pairs else [],
        "payload_hex": payload.hex(),
        "sig_basis": basis,
        "sig_protected_hex": sig_protected.hex(),
        "tbs_hex": tbs.hex(),
        "tbs_sha256": hashlib.sha256(tbs).hexdigest(),
        "signature_hex": signature.hex(),
        "message_hex": message.hex(),
        "tag": 18,
    }


def _protected_kind(raw: bytes) -> str:
    """Classify the protected bstr content: empty, a map, or neither."""
    if raw == b"":
        return "empty_bstr"
    try:
        node = cbor.parse(raw)
    except cbor.CborError:
        return "non_map"
    return "map" if node.kind == "map" else "non_map"


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", default=str(Path(__file__).parent / "vectors" / "fixtures.jsonl"))
    args = parser.parse_args()

    public = _pub_from_seed(ED25519_SEED)
    if public != ED25519_PUB_EXPECTED:
        print(f"FAIL: derived public key {public.hex()} != RFC 8032 §7.1 TEST 1 value")
        return 2
    print(f"Ed25519 key: seed={ED25519_SEED.hex()} pub={public.hex()} (RFC 8032 §7.1 TEST 1)")

    signer = Ed25519PrivateKey.from_private_bytes(ED25519_SEED)
    fixtures = [build(spec, signer) for spec in fixture_table()]

    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    with open(out, "w", encoding="utf-8") as handle:
        for fixture in fixtures:
            handle.write(json.dumps(fixture, sort_keys=True) + "\n")
    print(f"wrote {len(fixtures)} fixtures to {out}")
    for fixture in fixtures:
        print(
            f"  {fixture['fixture_id']:<3} {fixture['group']:<13} "
            f"prot={fixture['protected_raw_hex'] or '<empty>':<24} "
            f"basis={fixture['sig_basis']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
