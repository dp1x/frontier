"""Run the third-implementation cell over one or more fixture JSONL files.

Outputs the same matrix vocabulary as the parent runner plus the raw ciborium
observations, so CBOR map parsing can be compared with COSE verification.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
sys.path.insert(0, str(PARENT))
sys.path.insert(0, str(HERE))

import coset_adapter  # noqa: E402
import verify_fixtures  # noqa: E402
from run_matrix import _attribution, _classify_outcome, _row, _spec_verdict, _wire_facts  # noqa: E402

RAW_FIELDS = [
    "driver",
    "cbor_ok",
    "cbor_error",
    "cbor_outer_shape",
    "cbor_protected_kind",
    "cbor_protected_pairs",
    "cbor_protected_duplicate_keys",
    "cbor_unprotected_kind",
    "cbor_unprotected_pairs",
    "cbor_unprotected_duplicate_keys",
    "coset_decode_error",
    "coset_protected_entries",
    "coset_unprotected_entries",
    "coset_protected_alg",
    "coset_unprotected_alg",
    "coset_verify_ok",
    "coset_verify_error",
]

TSV_COLUMNS = [
    "fixture_id", "group", "library", "library_version", "spec_rule", "outcome",
    "spec_verdict", "decode_ok", "verify_ok", "effective_alg",
    "wire_protected_entries", "effective_phdr_len", "cbor_protected_pairs",
    "cbor_protected_duplicate_keys", "cbor_unprotected_pairs",
    "cbor_unprotected_duplicate_keys", "tbs_equals_raw_basis",
    "tbs_equals_declared_basis", "error",
]


def _tsv(row: dict) -> str:
    error = row["decode_error"] or row["verify_error"] or row["coset_verify_error"]
    values = [
        row["fixture_id"], row["group"], row["library"], row["library_version"],
        row["spec_rule"], row["outcome"], row["spec_verdict"], str(row["decode_ok"]),
        "" if row["verify_ok"] is None else str(row["verify_ok"]),
        row["effective_alg"], str(row["wire_protected_entries"]),
        str(row["effective_phdr_len"]), str(row["cbor_protected_pairs"]),
        str(row["cbor_protected_duplicate_keys"]), str(row["cbor_unprotected_pairs"]),
        str(row["cbor_unprotected_duplicate_keys"]), str(row["tbs_equals_raw_basis"]),
        str(row["tbs_equals_declared_basis"]),
        error.replace("\t", " ").replace("\n", " "),
    ]
    return "\t".join(values)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixtures", nargs="+", required=True)
    parser.add_argument("--evidence-out", default=str(HERE.parent.parent.parent / "teams" / "B-cose" / "evidence"))
    parser.add_argument("--prefix", default="coset")
    args = parser.parse_args()

    fixtures: list[dict] = []
    for path in args.fixtures:
        fixtures.extend(
            json.loads(line)
            for line in Path(path).read_text(encoding="utf-8").splitlines()
            if line.strip()
        )
    unverified = [
        fixture["fixture_id"] for fixture in fixtures
        if not verify_fixtures.verify_one(fixture)["ok"]
    ]
    if unverified:
        print(f"ABORT: fixture gate failed for {unverified}")
        return 2
    if not coset_adapter.available():
        print(f"ABORT: driver not found at {coset_adapter.driver_path()}")
        return 2

    out_dir = Path(args.evidence_out)
    out_dir.mkdir(parents=True, exist_ok=True)
    raw_path = out_dir / f"{args.prefix}_driver_raw.jsonl"
    results = coset_adapter.run_all(fixtures, raw_out=raw_path)
    twins = {
        fixture["twin_of"]: results.get(fixture["fixture_id"], {})
        for fixture in fixtures
        if fixture.get("twin_of")
    }

    rows: list[dict] = []
    for fixture in fixtures:
        facts = _wire_facts(fixture)
        result = results[fixture["fixture_id"]]
        row = _row(
            fixture, facts, coset_adapter.NAME, coset_adapter.VERSION,
            result, twins.get(fixture["fixture_id"]),
        )
        raw = result.get("raw", {})
        for field in RAW_FIELDS:
            row[field] = raw.get(field)
        rows.append(row)

    jsonl_path = out_dir / f"{args.prefix}_matrix.jsonl"
    tsv_path = out_dir / f"{args.prefix}_matrix.tsv"
    with jsonl_path.open("w", encoding="utf-8") as handle:
        for row in rows:
            handle.write(json.dumps(row, sort_keys=True) + "\n")
    with tsv_path.open("w", encoding="utf-8") as handle:
        handle.write("\t".join(TSV_COLUMNS) + "\n")
        for row in rows:
            handle.write(_tsv(row) + "\n")

    print(f"fixtures={len(fixtures)} library={coset_adapter.NAME} {coset_adapter.VERSION}")
    print(f"driver={coset_adapter.driver_path()}")
    print(f"outputs={jsonl_path},{tsv_path},{raw_path}")
    for row in rows:
        if row["spec_rule"] == "rfc9052-s9-single-map-duplicate":
            print(
                f"  {row['fixture_id']:<3} cbor_dups={row['cbor_protected_duplicate_keys']}/"
                f"{row['cbor_unprotected_duplicate_keys']} coset_decode={row['decode_ok']} "
                f"outcome={row['outcome']} verdict={row['spec_verdict']} "
                f"error={row['decode_error'] or row['verify_error']}"
            )
    counts: dict[str, int] = {}
    for row in rows:
        counts[row["outcome"]] = counts.get(row["outcome"], 0) + 1
    print(f"outcome_counts={counts}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
