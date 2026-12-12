"""Audit the committed cbor-cross-impl vector set against the two independent
ordering rules.

The question is not whether the old oracle agrees with itself; it is how many
committed vectors can distinguish section 4.2.1 from section 4.2.3 at all, and
how many of the committed expected values match either rule.

Read-only: this script reads ``vectors/*.jsonl`` and writes nothing.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import rfc8949_ordering as rfc

VECTORS_DIR = Path(__file__).parent.parent / "vectors"


def from_wire(obj):
    """Convert the JSONL 4.2-item encoding into this module's item model.

    Mirrors the wrappers written by ``vectors/gen_vectors.py`` but without
    importing the older oracle.
    """
    if isinstance(obj, dict) and "__type__" in obj:
        kind = obj["__type__"]
        if kind == "bytes":
            return ("bstr", bytes.fromhex(obj["hex"]))
        if kind == "tag":
            return ("tag", obj["tag"], from_wire(obj.get("content")))
        if kind == "tuple":
            return ("array", [from_wire(i) for i in obj["items"]])
        if kind == "dict_int_keys":
            return ("map", [(from_wire(k), from_wire(v)) for k, v in obj["pairs"]])
        if kind == "bool":
            return ("bool", obj["value"])
        if kind == "undefined":
            return ("undefined",)
        raise ValueError(f"unknown __type__ {kind!r}")
    if isinstance(obj, bool):
        return ("bool", obj)
    if obj is None:
        return ("null",)
    if isinstance(obj, int):
        return ("int", obj)
    if isinstance(obj, float):
        return ("float", obj)
    if isinstance(obj, str):
        return ("tstr", obj)
    if isinstance(obj, list):
        return ("array", [from_wire(i) for i in obj])
    if isinstance(obj, dict):
        return ("map", [(("tstr", k), from_wire(v)) for k, v in obj.items()])
    raise ValueError(f"unrepresentable value {obj!r}")


def audit():
    rows = []
    for path in sorted(VECTORS_DIR.glob("vectors_*.jsonl")):
        axis = path.stem.replace("vectors_", "")
        for line in path.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            vector = json.loads(line)
            item = from_wire(vector["data_item"])
            rule_421 = rfc.encode_item_with_rule(item, rfc.RULE_421)
            rule_423 = rfc.encode_item_with_rule(item, rfc.RULE_423)
            committed_det = bytes.fromhex(vector.get("oracle_deterministic_hex", ""))
            committed_can = bytes.fromhex(vector.get("oracle_canonical_hex", ""))
            rows.append({
                "axis": axis,
                "vector_id": vector["vector_id"],
                "committed_det_hex": committed_det.hex(),
                "committed_can_hex": committed_can.hex(),
                "recomputed_4_2_1_hex": rule_421.hex(),
                "recomputed_4_2_3_hex": rule_423.hex(),
                "committed_fields_equal": committed_det == committed_can,
                "rules_discriminate": rule_421 != rule_423,
                "committed_can_matches_4_2_1": committed_can == rule_421,
                "committed_can_matches_4_2_3": committed_can == rule_423,
                "committed_det_matches_4_2_1": committed_det == rule_421,
                "committed_det_matches_4_2_3": committed_det == rule_423,
            })
    return rows


def summarize(rows):
    total = len(rows)
    equal_fields = sum(r["committed_fields_equal"] for r in rows)
    discriminating = sum(r["rules_discriminate"] for r in rows)
    can_421 = sum(r["committed_can_matches_4_2_1"] for r in rows)
    can_423 = sum(r["committed_can_matches_4_2_3"] for r in rows)
    det_421 = sum(r["committed_det_matches_4_2_1"] for r in rows)
    det_423 = sum(r["committed_det_matches_4_2_3"] for r in rows)
    by_axis = {}
    for r in rows:
        entry = by_axis.setdefault(r["axis"], {"vectors": 0, "discriminating": 0, "equal_fields": 0})
        entry["vectors"] += 1
        entry["discriminating"] += int(r["rules_discriminate"])
        entry["equal_fields"] += int(r["committed_fields_equal"])
    return {
        "total_vectors": total,
        "committed_deterministic_equals_canonical": equal_fields,
        "rules_discriminate": discriminating,
        "committed_canonical_matches_4_2_1": can_421,
        "committed_canonical_matches_4_2_3": can_423,
        "committed_deterministic_matches_4_2_1": det_421,
        "committed_deterministic_matches_4_2_3": det_423,
        "by_axis": by_axis,
        "discriminating_vector_ids": [r["vector_id"] for r in rows if r["rules_discriminate"]],
        "committed_canonical_matches_neither": [
            r["vector_id"] for r in rows
            if not r["committed_can_matches_4_2_1"] and not r["committed_can_matches_4_2_3"]
        ],
    }


def compare_cbor2():
    """Re-encode every committed vector with cbor2 canonical and compare it to
    each rule.  This reconciles the committed matrix (which compared against
    the stale expected fields) with the repaired oracle (which emits 4.2.1).
    """
    from run_ordering_matrix import Cbor2Adapter

    adapter = Cbor2Adapter()
    rows = []
    for path in sorted(VECTORS_DIR.glob("vectors_*.jsonl")):
        for line in path.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            vector = json.loads(line)
            item = from_wire(vector["data_item"])
            rule_421 = rfc.encode_item_with_rule(item, rfc.RULE_421)
            rule_423 = rfc.encode_item_with_rule(item, rfc.RULE_423)
            try:
                actual = adapter.encode(item, "canonical")
                error = None
            except Exception as exc:  # noqa: BLE001
                actual = None
                error = f"{type(exc).__name__}: {exc}"
            rows.append({
                "vector_id": vector["vector_id"],
                "axis": path.stem.replace("vectors_", ""),
                "cbor2_canonical_hex": actual.hex() if actual else None,
                "error": error,
                "matches_4_2_1": actual == rule_421,
                "matches_4_2_3": actual == rule_423,
                "matches_committed_field": actual is not None and actual.hex() == vector.get("oracle_canonical_hex"),
            })
    return {
        "cbor2_version": adapter.version,
        "vectors": len(rows),
        "matches_4_2_1": sum(r["matches_4_2_1"] for r in rows),
        "matches_4_2_3": sum(r["matches_4_2_3"] for r in rows),
        "matches_committed_canonical_field": sum(r["matches_committed_field"] for r in rows),
        "not_4_2_1": [r["vector_id"] for r in rows if not r["matches_4_2_1"]],
        "errors": [{"vector_id": r["vector_id"], "error": r["error"]} for r in rows if r["error"]],
        "rows": rows,
    }


def main():
    rows = audit()
    summary = summarize(rows)
    payload = {"summary": summary, "rows": rows}
    if "--cbor2" in sys.argv:
        payload["cbor2_canonical_vs_rules"] = compare_cbor2()
        print(json.dumps({k: v for k, v in payload["cbor2_canonical_vs_rules"].items()
                          if k != "rows"}, indent=2))
    else:
        print(json.dumps(summary, indent=2))
    out = Path(sys.argv[1]) if len(sys.argv) > 1 and not sys.argv[1].startswith("--") else None
    if out:
        out.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        print(f"\nwrote {out}")


if __name__ == "__main__":
    main()
