"""JSON Schema enforcement: implementation contract, inventory, compatibility."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest
import yaml
from jsonschema import Draft202012Validator

from frontier.ids import PREFIXES
from frontier.schema_validation import (
    COMPAT_PATH,
    PARTIAL_SCOPE_NOTES,
    SCHEMA_BY_TYPE,
    format_schema_error,
    load_compat,
    load_schemas,
    schema_error_fingerprint,
    schema_gaps,
    validate_artifact_schemas,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
SCHEMA_ROOT = REPO_ROOT / "localdocs" / "schemas"
FIXTURE_ROOT = REPO_ROOT / "tests" / "fixtures" / "schema_phase5"
TOOL = REPO_ROOT / "tools" / "validate_schemas.py"
PHASE5_COUNTS = {"target": 7, "specification": 10, "proof": 3, "report": 25}
TYPE_DIRS_PHASE5 = {
    "target": "targets",
    "specification": "specifications",
    "proof": "proofs",
    "report": "reports",
}


def _implementation(**overrides) -> dict:
    doc = {
        "id": "imp-2026-0001",
        "type": "implementation",
        "status": "current",
        "created_at": "2026-01-01T00:00:00Z",
        "updated_at": "2026-01-01T00:00:00Z",
        "summary": "A small cohort implementation used as a schema fixture",
        "epistemic_status": "observation",
        "provenance": {
            "created_by": {"kind": "deterministic-tool"},
            "sources": ["https://example.invalid/source"],
        },
        "links": {"targets": ["tgt-2026-0001"]},
        "title": "Tiny cohort library",
        "name": "tiny",
        "repo": "https://example.invalid/tiny",
        "language": "Python",
        "version": "1.0.0",
        "adapter": {"path": "adapters/tiny.py", "version_in_adapter": "1.0.0"},
    }
    doc.update(overrides)
    return doc


def _mini_repo(repo_root: Path, *, ids: tuple[str, ...] = (), types=("implementation",)) -> Path:
    schema_dir = repo_root / "localdocs" / "schemas"
    schema_dir.mkdir(parents=True, exist_ok=True)
    for dtype in types:
        filename = SCHEMA_BY_TYPE[dtype]
        assert filename is not None
        (schema_dir / filename).write_bytes((SCHEMA_ROOT / filename).read_bytes())
    (repo_root / "knowledge" / "implementations").mkdir(parents=True, exist_ok=True)
    compat = repo_root / COMPAT_PATH
    compat.parent.mkdir(parents=True, exist_ok=True)
    # The fixture exceptions cover the canonical missing-name drift only.
    broken = _implementation()
    del broken["name"]
    validators, _ = load_schemas(REPO_ROOT)
    fingerprints = sorted(
        schema_error_fingerprint(error)
        for error in validators["implementation"].iter_errors(broken)
    )
    compat.write_text(
        yaml.safe_dump(
            {
                "version": 2,
                "policy": "default-only",
                "exceptions": {
                    aid: {
                        "reason": "test fixture legacy artifact",
                        "errors": fingerprints,
                    }
                    for aid in ids
                },
            },
            sort_keys=False,
        ),
        encoding="utf-8",
    )
    return repo_root


def _write_impl(root: Path, doc: dict, filename: str = "imp-2026-0001.yaml") -> Path:
    path = root / "knowledge" / "implementations" / filename
    path.write_text(yaml.safe_dump(doc, sort_keys=False), encoding="utf-8")
    return path


def test_inventory_covers_every_type_and_names_missing_schemas():
    assert set(SCHEMA_BY_TYPE) == set(PREFIXES)
    for dtype, count in PHASE5_COUNTS.items():
        assert SCHEMA_BY_TYPE[dtype] == f"{dtype}.schema.json"
        assert (SCHEMA_ROOT / f"{dtype}.schema.json").is_file()
        assert count > 0
    assert sum(filename is not None for filename in SCHEMA_BY_TYPE.values()) == 13
    expected_gaps = {"conjecture", "ai-io prompt"}
    assert set(schema_gaps()) == expected_gaps
    assert all(reason.strip() for reason in schema_gaps().values())
    assert set(PARTIAL_SCOPE_NOTES) <= {
        dtype for dtype, filename in SCHEMA_BY_TYPE.items() if filename
    }
    readme = (SCHEMA_ROOT / "README.md").read_text(encoding="utf-8")
    for dtype, filename in SCHEMA_BY_TYPE.items():
        assert dtype in readme
        if filename:
            assert filename in readme


def test_all_implementation_artifacts_pass_strict_schema():
    validators, errors = load_schemas(REPO_ROOT)
    assert errors == []
    validator = validators["implementation"]
    files = sorted((REPO_ROOT / "knowledge" / "implementations").glob("*.yaml"))
    assert len(files) == 28
    for path in files:
        doc = yaml.safe_load(path.read_text(encoding="utf-8"))
        assert list(validator.iter_errors(doc)) == [], path.name


def test_imp_2026_0028_passes_without_an_exception():
    compat, compat_errors = load_compat(REPO_ROOT)
    assert compat_errors == []
    assert "imp-2026-0028" not in compat
    result = validate_artifact_schemas(REPO_ROOT, strict=True)
    assert not [error for error in result.errors if "imp-2026-0028" in error]


def test_real_repo_default_passes_and_strict_reports_exact_paths():
    default = validate_artifact_schemas(REPO_ROOT)
    assert default.errors == []
    assert default.raw_errors > 0
    assert len(default.suppressed_artifacts) == len(load_compat(REPO_ROOT)[0])
    strict = validate_artifact_schemas(REPO_ROOT, strict=True)
    assert strict.ok is False
    assert len(strict.errors) > 100
    assert any(
        error.startswith("missions/") or error.startswith("knowledge/") for error in strict.errors
    )
    assert any("schema " in error and " at $" in error for error in strict.errors)


def test_missing_required_field_is_refused(repo_root: Path):
    root = _mini_repo(repo_root)
    doc = _implementation()
    del doc["name"]
    path = _write_impl(root, doc)
    errors = validate_artifact_schemas(root).errors
    assert any("schema required at $" in error and "name" in error for error in errors)
    assert any(path.name in error for error in errors)


def test_wrong_field_type_is_refused(repo_root: Path):
    root = _mini_repo(repo_root)
    _write_impl(root, _implementation(version=42))
    errors = validate_artifact_schemas(root).errors
    assert any("$.version" in error for error in errors)


def test_invalid_enum_is_refused(repo_root: Path):
    root = _mini_repo(repo_root)
    _write_impl(root, _implementation(status="bogus"))
    errors = validate_artifact_schemas(root).errors
    assert any("schema enum at $.status" in error for error in errors)


def test_malformed_relationships_are_refused(repo_root: Path):
    root = _mini_repo(repo_root)
    cases = [
        ({"links": {"targets": ["not-an-artifact-id"]}}, "$.links.targets[0]"),
        ({"links": ["tgt-2026-0001"]}, "$.links"),
        ({"supersedes": {"corrects": ["bad-id"]}}, "$.supersedes.corrects[0]"),
        ({"supersedes": {"unvalidated": ["imp-2026-0002"]}}, "$.supersedes"),
    ]
    for overrides, location in cases:
        _write_impl(root, _implementation(**overrides))
        errors = validate_artifact_schemas(root).errors
        assert any(location in error for error in errors), (overrides, errors)


def test_unknown_top_level_field_is_refused(repo_root: Path):
    root = _mini_repo(repo_root)
    _write_impl(root, _implementation(unexpected_field="not in the contract"))
    errors = validate_artifact_schemas(root).errors
    assert any("Additional properties are not allowed" in error for error in errors)


def test_allowlist_suppresses_only_listed_artifacts(repo_root: Path):
    root = _mini_repo(repo_root, ids=("imp-2026-0001",))
    broken = _implementation()
    del broken["name"]
    _write_impl(root, broken)
    _write_impl(root, dict(broken, id="imp-2026-0002"), "imp-2026-0002.yaml")

    default = validate_artifact_schemas(root)
    assert default.ok is False
    assert not [error for error in default.errors if "imp-2026-0001.yaml" in error]
    assert any("imp-2026-0002.yaml" in error for error in default.errors)

    strict = validate_artifact_schemas(root, strict=True)
    assert any("imp-2026-0001.yaml" in error for error in strict.errors)
    assert any("imp-2026-0002.yaml" in error for error in strict.errors)


def test_stale_allowlist_entry_is_an_error(repo_root: Path):
    root = _mini_repo(repo_root, ids=("imp-2026-0001",))
    _write_impl(root, _implementation())
    default = validate_artifact_schemas(root)
    assert any("stale exception" in error for error in default.errors)
    assert validate_artifact_schemas(root, strict=True).ok is True


def test_unknown_allowlist_id_is_an_error(repo_root: Path):
    root = _mini_repo(repo_root, ids=("imp-2026-0099",))
    _write_impl(root, _implementation())
    errors = validate_artifact_schemas(root).errors
    assert any("imp-2026-0099" in error and "does not exist" in error for error in errors)


def test_malformed_allowlist_fails_closed(repo_root: Path):
    root = _mini_repo(repo_root)
    (root / COMPAT_PATH).write_text(
        "version: 1\npolicy: waive-everything\nexceptions: {}\n", encoding="utf-8"
    )
    errors = validate_artifact_schemas(root).errors
    assert any(COMPAT_PATH.as_posix() in error and "policy" in error for error in errors)


def test_format_error_names_json_location():
    validator = Draft202012Validator({"type": "object", "required": ["x"]})
    error = next(validator.iter_errors({}))
    message = format_schema_error(Path("knowledge/implementations/imp-x.yaml"), error)
    assert message.startswith("knowledge/implementations/imp-x.yaml: schema required at $:")
    assert "'x' is a required property" in message


def test_cli_strict_flag_changes_allowlist_behaviour(repo_root: Path, capsys):
    from frontier.cli import main

    root = _mini_repo(repo_root, ids=("imp-2026-0001",))
    broken = _implementation()
    del broken["name"]
    _write_impl(root, broken)
    target = yaml.safe_load(
        "id: tgt-2026-0001\ntype: target\nstatus: active\n"
        "created_at: '2026-01-01T00:00:00Z'\nupdated_at: '2026-01-01T00:00:00Z'\n"
        "summary: fixture target\nepistemic_status: hypothesis\n"
        "provenance:\n  created_by:\n    kind: deterministic-tool\n"
        "  sources: ['https://example.invalid/source']\n"
        "links:\n  specifications: []\n"
        "title: Fixture target\nselection_rationale: Fixture rationale\n"
    )
    target_path = root / "knowledge" / "targets" / "tgt-2026-0001.yaml"
    target_path.parent.mkdir(parents=True, exist_ok=True)
    target_path.write_text(yaml.safe_dump(target, sort_keys=False), encoding="utf-8")

    assert main(["validate", "--repo", str(root)]) == 0
    default_out = capsys.readouterr().out
    assert "structurally consistent" in default_out
    assert main(["validate", "--repo", str(root), "--strict-schemas"]) == 1
    strict_out = capsys.readouterr().err
    assert "schema required at $" in strict_out


def test_standalone_tool_default_and_strict(repo_root: Path):
    root = _mini_repo(repo_root, ids=("imp-2026-0001",))
    broken = _implementation()
    del broken["name"]
    _write_impl(root, broken)

    default = subprocess.run(
        [sys.executable, str(TOOL), "--repo", str(root)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert default.returncode == 0, default.stderr
    assert "legacy exceptions applied: 1 artifact(s)" in default.stdout

    strict = subprocess.run(
        [sys.executable, str(TOOL), "--repo", str(root), "--strict"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert strict.returncode == 1
    assert "schema required at $" in strict.stderr


def test_standalone_tool_refuses_a_repo_without_schemas(tmp_path: Path):
    result = subprocess.run(
        [sys.executable, str(TOOL), "--repo", str(tmp_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 2
    assert "no JSON Schemas found" in result.stderr


@pytest.mark.parametrize("dtype", list(PHASE5_COUNTS))
def test_real_phase5_artifacts_pass_strict_schema(dtype: str):
    validators, errors = load_schemas(REPO_ROOT)
    assert errors == []
    validator = validators[dtype]
    files = sorted((REPO_ROOT / "knowledge" / TYPE_DIRS_PHASE5[dtype]).glob("*.yaml"))
    assert len(files) == PHASE5_COUNTS[dtype]
    for path in files:
        doc = yaml.safe_load(path.read_text(encoding="utf-8"))
        assert list(validator.iter_errors(doc)) == [], path.as_posix()


def test_phase5_types_add_no_strict_errors_or_compat_entries():
    compat, compat_errors = load_compat(REPO_ROOT)
    assert compat_errors == []
    phase5_prefixes = ("tgt-", "spc-", "prf-", "rpt-")
    assert not [aid for aid in compat if aid.startswith(phase5_prefixes)]
    strict = validate_artifact_schemas(REPO_ROOT, strict=True)
    phase5_paths = (
        "knowledge/targets/",
        "knowledge/specifications/",
        "knowledge/proofs/",
        "knowledge/reports/",
    )
    assert not [error for error in strict.errors if error.startswith(phase5_paths)]


def _fixture_repo(repo_root: Path, dtype: str, filename: str) -> tuple[Path, Path]:
    root = _mini_repo(repo_root, types=(dtype,))
    destination = root / "knowledge" / TYPE_DIRS_PHASE5[dtype] / filename
    destination.write_bytes((FIXTURE_ROOT / filename).read_bytes())
    return root, destination


@pytest.mark.parametrize(
    "filename,dtype,expected",
    [
        ("target_missing_title.yaml", "target", ("schema required at $:", "title")),
        (
            "specification_wrong_links_type.yaml",
            "specification",
            ("schema type at $.links",),
        ),
        ("proof_invalid_status.yaml", "proof", ("schema enum at $.status",)),
        (
            "report_malformed_relationships.yaml",
            "report",
            (
                "schema pattern at $.links.findings[0]",
                "schema additionalProperties at $",
            ),
        ),
        (
            "proof_bad_kernel_check.yaml",
            "proof",
            ("schema type at $.kernel_check.sorries", "does not match"),
        ),
        (
            "specification_bad_normative_block.yaml",
            "specification",
            (
                "schema required at $.document_identity",
                "schema required at $.normative_propositions[0]",
            ),
        ),
    ],
)
def test_phase5_negative_fixtures_name_path_and_failure(
    repo_root: Path, filename: str, dtype: str, expected: tuple[str, ...]
):
    root, destination = _fixture_repo(repo_root, dtype, filename)
    result = validate_artifact_schemas(root)
    assert result.ok is False
    rel = destination.relative_to(root).as_posix()
    matching = [error for error in result.errors if error.startswith(f"{rel}:")]
    assert matching, result.errors
    joined = "\n".join(matching)
    for fragment in expected:
        assert fragment in joined, (filename, fragment, matching)


def test_allowlist_suppresses_only_its_documented_error(repo_root: Path):
    root = _mini_repo(repo_root, ids=("imp-2026-0001",))
    broken = _implementation()
    del broken["name"]
    path = _write_impl(root, broken)
    default = validate_artifact_schemas(root)
    assert default.ok is True
    assert default.suppressed_errors == 2
    assert default.suppressed_artifacts == {"imp-2026-0001"}
    assert not [error for error in default.errors if path.name in error]
    assert validate_artifact_schemas(root, strict=True).ok is False


def test_allowlist_rejects_undocumented_error(repo_root: Path):
    # GADV-P5-003: reason text says "missing name", but the artifact now has a
    # different failure (version: 42). Default validation must not suppress it.
    root = _mini_repo(repo_root, ids=("imp-2026-0001",))
    path = _write_impl(root, _implementation(version=42))
    default = validate_artifact_schemas(root)
    assert default.ok is False
    assert any(path.name in error and "$.version" in error for error in default.errors)
    assert any("stale exception fingerprint" in error for error in default.errors)
    assert validate_artifact_schemas(root, strict=True).ok is False


def test_allowlist_reports_new_error_beside_documented_error(repo_root: Path):
    root = _mini_repo(repo_root, ids=("imp-2026-0001",))
    broken = _implementation()
    del broken["name"]
    broken["version"] = 42
    path = _write_impl(root, broken)
    default = validate_artifact_schemas(root)
    assert default.ok is False
    assert any(path.name in error and "$.version" in error for error in default.errors)
    assert default.suppressed_errors >= 1


def test_stale_fingerprint_fails_default_but_not_strict(repo_root: Path):
    root = _mini_repo(repo_root, ids=("imp-2026-0001",))
    _write_impl(root, _implementation())
    default = validate_artifact_schemas(root)
    assert default.ok is False
    assert any(
        "imp-2026-0001" in error and "stale exception fingerprint" in error
        for error in default.errors
    )
    assert validate_artifact_schemas(root, strict=True).ok is True


@pytest.mark.parametrize(
    "entry",
    [
        {"reason": "legacy"},
        {"reason": "legacy", "errors": []},
        {"reason": "legacy", "errors": "$.version: anyOf@3020fa12"},
        {"reason": "legacy", "errors": ["$.version: anyOf"]},
        {"reason": "legacy", "errors": ["$.version: bogus@3020fa12"]},
        {"reason": "legacy", "errors": ["$.version: anyOf@ABCDEF12"]},
        {
            "reason": "legacy",
            "errors": ["$.version: anyOf@3020fa12", "$.version: anyOf@3020fa12"],
        },
        {
            "reason": "legacy",
            "errors": ["$.version: anyOf@3020fa12"],
            "extra": "unexpected",
        },
    ],
)
def test_malformed_fingerprints_fail_closed(repo_root: Path, entry: dict):
    root = _mini_repo(repo_root)
    (root / COMPAT_PATH).write_text(
        yaml.safe_dump(
            {
                "version": 2,
                "policy": "default-only",
                "exceptions": {"imp-2026-0001": entry},
            },
            sort_keys=False,
        ),
        encoding="utf-8",
    )
    _write_impl(root, _implementation(version=42))
    default = validate_artifact_schemas(root)
    assert default.ok is False
    assert any(COMPAT_PATH.as_posix() in error for error in default.errors)


def test_malformed_exception_id_fails_closed(repo_root: Path):
    root = _mini_repo(repo_root)
    (root / COMPAT_PATH).write_text(
        yaml.safe_dump(
            {
                "version": 2,
                "policy": "default-only",
                "exceptions": {
                    "not-an-id": {"reason": "legacy", "errors": ["$: required@f7c2960b"]}
                },
            },
            sort_keys=False,
        ),
        encoding="utf-8",
    )
    errors = validate_artifact_schemas(root).errors
    assert any("not-an-id" in error and "not an artifact ID" in error for error in errors)
