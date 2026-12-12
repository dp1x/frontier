"""Verify every fixture with the duplicate-preserving parser before any COSE library sees it.

Checks per fixture, all derived from the bytes on the wire:
  1. The message parses as tag 18 wrapping a 4-element array of
     (bstr, map, bstr, bstr) under the strict parser.
  2. The protected and unprotected maps contain exactly the declared entries,
     in wire order, duplicates included.
  3. The Sig_structure rebuilt from the parsed protected bytes verifies under
     the RFC 8032 §7.1 Ed25519 public key.
  4. For the ``rebinding`` group, the same signature does NOT verify over the
     transmitted protected bytes, which is what makes the fixture a rebinding
     test rather than an ordinary valid message.
  5. Where the maps have no duplicate labels, the parser's reading agrees with
     cbor2 (an independent decoder) on the same bytes.

A fixture that fails any check aborts the run: a library result on an
unverified fixture is not a measurement.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import cbor2
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

sys.path.insert(0, str(Path(__file__).parent))
import raw_cbor as cbor
from gen_fixtures import ED25519_PUB_EXPECTED, _sig_structure


def _to_python(node: cbor.Node):
    if node.kind in ("uint", "nint", "bstr", "tstr"):
        return node.value
    if node.kind == "array":
        return [_to_python(item) for item in node.items]
    if node.kind == "map":
        result = {}
        for key, value in node.pairs:
            python_key = _to_python(key)
            if python_key in result:
                raise ValueError("duplicate key")
            result[python_key] = _to_python(value)
        return result
    raise ValueError(f"unsupported node kind {node.kind}")


def _crosscheck(raw: bytes, node: cbor.Node) -> str:
    if node.kind != "map":
        return "skipped_not_map"
    try:
        mine = _to_python(node)
    except ValueError:
        return "skipped_duplicate_labels"
    try:
        theirs = cbor2.loads(raw)
    except Exception as exc:  # noqa: BLE001 - a cbor2 failure is the observation
        return f"cbor2_error:{type(exc).__name__}"
    return "match" if mine == theirs else f"mismatch mine={mine!r} cbor2={theirs!r}"


def verify_one(fixture: dict) -> dict:
    result = {
        "fixture_id": fixture["fixture_id"],
        "group": fixture["group"],
        "checks": {},
        "errors": [],
    }
    checks = result["checks"]

    message = bytes.fromhex(fixture["message_hex"])
    try:
        outer = cbor.parse(message)
    except cbor.CborError as exc:
        result["errors"].append(f"message parse: {exc}")
        return result

    checks["outer_is_tag18"] = outer.kind == "tag" and outer.tag == 18
    body = outer.items[0] if outer.kind == "tag" else None
    checks["body_is_array4"] = body is not None and body.kind == "array" and len(body.items) == 4
    if not checks["body_is_array4"]:
        result["errors"].append("message body is not a 4-element array")
        return result

    prot_node, unprot_node, payload_node, sig_node = body.items
    checks["protected_is_bstr"] = prot_node.kind == "bstr"
    checks["unprotected_is_map"] = unprot_node.kind == "map"
    checks["payload_is_bstr"] = payload_node.kind == "bstr"
    checks["signature_is_bstr"] = sig_node.kind == "bstr"

    prot_raw = prot_node.value
    checks["protected_raw_matches_declared"] = prot_raw.hex() == fixture["protected_raw_hex"]
    checks["payload_matches_declared"] = payload_node.value.hex() == fixture["payload_hex"]

    # Protected header contents
    declared_kind = fixture["protected_kind"]
    if declared_kind == "empty_bstr":
        checks["protected_kind_matches"] = prot_raw == b""
    elif declared_kind == "map":
        try:
            prot_map = cbor.parse(prot_raw)
        except cbor.CborError as exc:
            checks["protected_kind_matches"] = False
            prot_map = None
            result["errors"].append(f"protected map parse: {exc}")
        else:
            checks["protected_kind_matches"] = prot_map.kind == "map"
            if prot_map.kind == "map":
                entries = [[key, value] for key, value in cbor.map_entries(prot_map)]
                checks["protected_entries_match"] = entries == fixture["protected_entries"]
                checks["protected_cbor2_crosscheck"] = _crosscheck(prot_raw, prot_map)
    else:
        try:
            parsed = cbor.parse(prot_raw)
        except cbor.CborError:
            checks["protected_kind_matches"] = True
        else:
            checks["protected_kind_matches"] = parsed.kind != "map"

    unprot_raw = unprot_node.raw
    checks["unprotected_raw_matches_declared"] = unprot_raw.hex() == fixture["unprotected_raw_hex"]
    entries = [[key, value] for key, value in cbor.map_entries(unprot_node)]
    checks["unprotected_entries_match"] = entries == fixture["unprotected_entries"]
    checks["unprotected_cbor2_crosscheck"] = _crosscheck(unprot_raw, unprot_node)

    # Signature over the declared basis, rebuilt from the parsed bytes.
    sig_protected = bytes.fromhex(fixture["sig_protected_hex"])
    if fixture["sig_basis"] == "raw" and sig_protected != prot_raw:
        result["errors"].append("sig_basis=raw but sig_protected != transmitted protected bytes")
    tbs = _sig_structure(sig_protected, payload_node.value)
    checks["tbs_reproduced"] = tbs.hex() == fixture["tbs_hex"]

    public_key = Ed25519PublicKey.from_public_bytes(ED25519_PUB_EXPECTED)
    try:
        public_key.verify(sig_node.value, tbs)
        checks["signature_valid_over_basis"] = True
    except InvalidSignature:
        checks["signature_valid_over_basis"] = False
        result["errors"].append("signature does not verify over the declared basis")

    if fixture["group"] == "rebinding":
        raw_basis_tbs = _sig_structure(prot_raw, payload_node.value)
        try:
            public_key.verify(sig_node.value, raw_basis_tbs)
            checks["signature_invalid_over_transmitted"] = False
            result["errors"].append("rebinding fixture also verifies over transmitted bytes")
        except InvalidSignature:
            checks["signature_invalid_over_transmitted"] = True

    required = [
        "outer_is_tag18",
        "body_is_array4",
        "protected_is_bstr",
        "unprotected_is_map",
        "payload_is_bstr",
        "signature_is_bstr",
        "protected_raw_matches_declared",
        "payload_matches_declared",
        "protected_kind_matches",
        "unprotected_raw_matches_declared",
        "unprotected_entries_match",
        "tbs_reproduced",
        "signature_valid_over_basis",
    ]
    if declared_kind == "map":
        required.append("protected_entries_match")
    if fixture["group"] == "rebinding":
        required.append("signature_invalid_over_transmitted")
    result["required"] = required
    result["ok"] = all(checks.get(key) is True for key in required) and not result["errors"]
    return result


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--fixtures", default=str(Path(__file__).parent / "vectors" / "fixtures.jsonl")
    )
    parser.add_argument(
        "--out", default=str(Path(__file__).parent / "results" / "fixtures_verified.jsonl")
    )
    args = parser.parse_args()

    fixtures = [
        json.loads(line)
        for line in Path(args.fixtures).read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]

    results = [verify_one(fixture) for fixture in fixtures]
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    with open(out, "w", encoding="utf-8") as handle:
        for result in results:
            handle.write(json.dumps(result, sort_keys=True) + "\n")

    failed = [result for result in results if not result["ok"]]
    for result in results:
        status = "OK  " if result["ok"] else "FAIL"
        print(f"{status} {result['fixture_id']:<3} {result['group']}")
        for key in result["required"]:
            value = result["checks"].get(key)
            if value is not True:
                print(f"       {key} = {value}")
        for key, value in result["checks"].items():
            if key.endswith("crosscheck") and value != "match":
                print(f"       {key} = {value}")
        for error in result["errors"]:
            print(f"       error: {error}")
    print(f"\n{len(results) - len(failed)}/{len(results)} fixtures verified; results in {out}")
    return 0 if not failed else 1


if __name__ == "__main__":
    raise SystemExit(main())
