"""Run the duplicate-label matrix: every fixture against every available library.

Verdict vocabulary (per the operation contract):

  ACCEPT            decode succeeded and the signature verified
  SIGNATURE_REJECTED decode succeeded, signature did not verify (library returned False)
  VERIFY_REJECT     decode succeeded, verification raised
  DECODE_REJECT     decode raised; verify never ran
  NOT_TESTED        the fixture was not run against this library

  spec_verdict, duplicate-bearing fixtures only:
  CONFORMANT        the parser failed the parse step, which RFC 9052 §9 names
                    as one of the two acceptable ways to enforce its MUST NOT
  NONCONFORMANT     the library parsed and processed a message whose map
                    repeats a label; §9 forbids that
  N/A               the fixture does not carry a repeated label in one map,
                    so §9's duplicate sentence does not apply to it

  The classification is made from the library's own behaviour; the RFC text is
  quoted in the report, not paraphrased here.
"""

from __future__ import annotations

import argparse
import importlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / "adapters"))
import raw_cbor as cbor  # noqa: E402
from gen_fixtures import _sig_structure  # noqa: E402

ADAPTER_MODULES = ["pycose_adapter", "go_cose_adapter"]


def _wire_facts(fixture: dict) -> dict:
    """Facts derived from the bytes on the wire, not from any library."""
    prot = _entries(fixture["protected_raw_hex"])
    unprot = _entries(fixture["unprotected_raw_hex"])
    prot_labels = [label for label, _ in prot]
    unprot_labels = [label for label, _ in unprot]

    duplicate_protected = _has_repeat(prot_labels)
    duplicate_unprotected = _has_repeat(unprot_labels)
    overlap = sorted(set(prot_labels) & set(unprot_labels))

    if duplicate_protected:
        scope = "protected_single_map"
        rule = "rfc9052-s9-single-map-duplicate"
    elif duplicate_unprotected:
        scope = "unprotected_single_map"
        rule = "rfc9052-s9-single-map-duplicate"
    elif overlap:
        scope = "cross_bucket"
        rule = "rfc9052-s3-cross-bucket-should"
    elif fixture["group"] == "alias":
        scope = "alias_distinct_labels"
        rule = "none"
    elif fixture["group"] == "malformed":
        scope = "malformed_other"
        rule = "none"
    else:
        scope = "none"
        rule = "none"

    return {
        "protected_entries": prot,
        "unprotected_entries": unprot,
        "protected_label_count": len(prot_labels),
        "unprotected_label_count": len(unprot_labels),
        "duplicate_protected": duplicate_protected,
        "duplicate_unprotected": duplicate_unprotected,
        "cross_bucket_overlap": overlap,
        "duplicate_scope": scope,
        "spec_rule": rule,
    }


def _has_repeat(labels: list[str]) -> bool:
    seen = set()
    for label in labels:
        if label in seen:
            return True
        seen.add(label)
    return False


def _entries(raw_hex: str) -> list[tuple[str, str]]:
    if not raw_hex:
        return []
    try:
        node = cbor.parse(bytes.fromhex(raw_hex))
    except cbor.CborError:
        return []
    if node.kind != "map":
        return []
    return cbor.map_entries(node)


def _tbs_for(fixture: dict, protected_content: bytes) -> bytes:
    return _sig_structure(protected_content, bytes.fromhex(fixture["payload_hex"]))


def _classify_outcome(result: dict) -> str:
    if not result.get("decode_ok"):
        return "DECODE_REJECT" if result.get("decode_error") else "NOT_TESTED"
    verify_ok = result.get("verify_ok")
    if verify_ok is True:
        return "ACCEPT"
    if verify_ok is False:
        return "SIGNATURE_REJECTED"
    if result.get("verify_error"):
        return "VERIFY_REJECT"
    return "NOT_TESTED"


def _spec_verdict(rule: str, outcome: str, attribution: str) -> str:
    if rule != "rfc9052-s9-single-map-duplicate":
        return "N/A"
    if attribution == "PARSED":
        return "NONCONFORMANT"
    if attribution == "REJECTED_DUPLICATE_ATTRIBUTABLE":
        return "CONFORMANT"
    if attribution == "REJECTED_OTHER_CAUSE":
        return "REJECTED_NOT_ATTRIBUTABLE"
    return "REJECTED_UNATTRIBUTED"


def _attribution(result: dict, twin_result: dict | None) -> str:
    """Was a rejection caused by the duplicate label, or by something else?

    A message with a repeated label and an invalid *value* fails decode whether
    or not the repeat is present.  The twin fixture carries the same invalid
    value with no repeat: if the twin also fails, the duplicate was not the
    cause and the cell is no evidence about §9 either way.
    """
    if result.get("decode_ok"):
        return "PARSED"
    if result.get("duplicate_hint"):
        return "REJECTED_DUPLICATE_ATTRIBUTABLE"
    if twin_result is None:
        return "REJECTED_UNATTRIBUTED"
    if twin_result.get("decode_ok"):
        return "REJECTED_DUPLICATE_ATTRIBUTABLE"
    return "REJECTED_OTHER_CAUSE"


def _row(
    fixture: dict, facts: dict, lib: str, version: str, result: dict, twin_result: dict | None
) -> dict:
    outcome = _classify_outcome(result)
    attribution = _attribution(result, twin_result)
    raw_basis = bytes.fromhex(fixture["protected_raw_hex"])
    declared_basis = bytes.fromhex(fixture["sig_protected_hex"])
    tbs_lib = result.get("sig_structure_hex", "")
    tbs_raw = _tbs_for(fixture, raw_basis).hex()
    tbs_declared = _tbs_for(fixture, declared_basis).hex()

    return {
        "fixture_id": fixture["fixture_id"],
        "group": fixture["group"],
        "description": fixture["description"],
        "spec_rule": facts["spec_rule"],
        "duplicate_scope": facts["duplicate_scope"],
        "library": lib,
        "library_version": version,
        "outcome": outcome,
        "spec_verdict": _spec_verdict(facts["spec_rule"], outcome, attribution),
        "duplicate_attribution": attribution,
        "decode_ok": bool(result.get("decode_ok")),
        "decode_error": result.get("decode_error", ""),
        "verify_ok": result.get("verify_ok"),
        "verify_error": result.get("verify_error", ""),
        "effective_alg": result.get("alg", ""),
        "effective_alg_error": result.get("alg_error", ""),
        "effective_phdr": result.get("phdr", ""),
        "effective_phdr_len": result.get("phdr_len"),
        "wire_protected_entries": facts["protected_label_count"],
        "effective_uhdr": result.get("uhdr", ""),
        "effective_uhdr_len": result.get("uhdr_len"),
        "wire_unprotected_entries": facts["unprotected_label_count"],
        "tbs_used_hex": tbs_lib,
        "tbs_equals_raw_basis": tbs_lib == tbs_raw,
        "tbs_equals_declared_basis": tbs_lib == tbs_declared,
        "sig_basis": fixture["sig_basis"],
        "duplicate_hint": result.get("duplicate_hint", ""),
    }


TSV_COLUMNS = [
    "fixture_id",
    "group",
    "library",
    "library_version",
    "spec_rule",
    "outcome",
    "spec_verdict",
    "decode_ok",
    "effective_alg",
    "wire_protected_entries",
    "effective_phdr_len",
    "tbs_equals_raw_basis",
    "tbs_equals_declared_basis",
    "error",
]


def _tsv_row(row: dict) -> str:
    error = row["decode_error"] or row["verify_error"] or row["effective_alg_error"]
    values = [
        row["fixture_id"],
        row["group"],
        row["library"],
        row["library_version"],
        row["spec_rule"],
        row["outcome"],
        row["spec_verdict"],
        str(row["decode_ok"]),
        row["effective_alg"],
        str(row["wire_protected_entries"]),
        str(row["effective_phdr_len"]),
        str(row["tbs_equals_raw_basis"]),
        str(row["tbs_equals_declared_basis"]),
        error.replace("\t", " ").replace("\n", " "),
    ]
    return "\t".join(values)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--fixtures", default=str(HERE / "vectors" / "fixtures.jsonl"))
    parser.add_argument("--verified", default=str(HERE / "results" / "fixtures_verified.jsonl"))
    parser.add_argument("--results", default=str(HERE / "results"))
    args = parser.parse_args()

    fixtures = [
        json.loads(line)
        for line in Path(args.fixtures).read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    verified = {
        payload["fixture_id"]: payload
        for payload in (
            json.loads(line)
            for line in Path(args.verified).read_text(encoding="utf-8").splitlines()
            if line.strip()
        )
    }
    unverified = [fixture["fixture_id"] for fixture in fixtures if not verified.get(
        fixture["fixture_id"], {}
    ).get("ok")]
    if unverified:
        print(f"ABORT: fixtures not verified by the raw parser: {unverified}")
        return 2

    adapters = []
    for module_name in ADAPTER_MODULES:
        try:
            module = importlib.import_module(module_name)
        except Exception as exc:  # noqa: BLE001 - an unimportable adapter is recorded
            print(f"[adapter unavailable] {module_name}: {type(exc).__name__}: {exc}")
            continue
        adapters.append(module)

    rows: list[dict] = []
    for module in adapters:
        if hasattr(module, "run_all"):
            if not getattr(module, "available", lambda: True)():
                print(f"[adapter unavailable] {module.NAME}: driver binary not found")
                continue
            results = module.run_all(fixtures)
        else:
            results = {fixture["fixture_id"]: module.run(fixture) for fixture in fixtures}
        twins = {
            fixture["twin_of"]: results.get(fixture["fixture_id"], {})
            for fixture in fixtures
            if fixture.get("twin_of")
        }
        for fixture in fixtures:
            facts = _wire_facts(fixture)
            result = results.get(fixture["fixture_id"], {})
            rows.append(
                _row(
                    fixture,
                    facts,
                    module.NAME,
                    module.VERSION,
                    result,
                    twins.get(fixture["fixture_id"]),
                )
            )

    results_dir = Path(args.results)
    results_dir.mkdir(parents=True, exist_ok=True)
    with open(results_dir / "matrix.jsonl", "w", encoding="utf-8") as handle:
        for row in rows:
            handle.write(json.dumps(row, sort_keys=True) + "\n")
    with open(results_dir / "matrix.tsv", "w", encoding="utf-8") as handle:
        handle.write("\t".join(TSV_COLUMNS) + "\n")
        for row in rows:
            handle.write(_tsv_row(row) + "\n")

    libraries = sorted({row["library"] for row in rows})
    print(f"fixtures: {len(fixtures)}   libraries: {libraries}   cells: {len(rows)}")
    header = f"{'fixture':<8}{'group':<13}" + "".join(f"{lib:>22}" for lib in libraries)
    print(header)
    print("-" * len(header))
    for fixture in fixtures:
        line = f"{fixture['fixture_id']:<8}{fixture['group']:<13}"
        for lib in libraries:
            cell = next(
                row for row in rows
                if row["fixture_id"] == fixture["fixture_id"] and row["library"] == lib
            )
            label = cell["outcome"]
            if cell["spec_verdict"] != "N/A":
                label += "/" + ("OK" if cell["spec_verdict"] == "CONFORMANT" else "VIOL")
            line += f"{label:>22}"
        print(line)

    print("\nPer-library outcome counts:")
    for lib in libraries:
        counts: dict[str, int] = {}
        for row in rows:
            if row["library"] == lib:
                counts[row["outcome"]] = counts.get(row["outcome"], 0) + 1
        print(f"  {lib}: {counts}")

    print("\nDuplicate-bearing fixtures (spec_rule = rfc9052-s9-single-map-duplicate):")
    for row in rows:
        if row["spec_rule"] == "rfc9052-s9-single-map-duplicate":
            print(
                f"  {row['library']:<10} {row['fixture_id']:<3} {row['outcome']:<19} "
                f"{row['spec_verdict']:<14} alg={row['effective_alg'] or '-'} "
                f"phdr {row['wire_protected_entries']}->{row['effective_phdr_len']} "
                f"tbs_raw={row['tbs_equals_raw_basis']}"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
