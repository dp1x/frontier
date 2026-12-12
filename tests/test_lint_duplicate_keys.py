"""Duplicate YAML mapping keys are rejected, with the file and the path.

PyYAML keeps the last value of a repeated key without a warning, so a duplicate
is a silent data-loss defect. `msn-2026-0023` is the live example: a real
`terminal_reason` and a second `terminal_reason: null`.
"""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest

from frontier.lint import find_duplicate_keys

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOL = REPO_ROOT / "tools" / "lint_artifacts.py"

ENVELOPE = (
    "id: msn-2026-0001\n"
    "type: mission\n"
    "status: pending\n"
    "created_at: x\n"
    "updated_at: x\n"
    "summary: s\n"
    "epistemic_status: hypothesis\n"
    "provenance: {}\n"
    "links: {}\n"
)


def test_clean_document_has_no_duplicates():
    text = "id: x\nlinks:\n  findings: [fnd-2026-0001]\n"
    assert find_duplicate_keys(text) == []


def test_top_level_duplicate_reports_path_and_lines():
    duplicates = find_duplicate_keys("summary: first\nid: x\nsummary: second\n")
    assert len(duplicates) == 1
    duplicate = duplicates[0]
    assert duplicate.key == "summary"
    assert duplicate.path == "summary"
    assert duplicate.line == 3
    assert duplicate.first_line == 1
    assert "duplicate mapping key 'summary'" in duplicate.message()
    assert "line 3" in duplicate.message()


def test_nested_duplicate_reports_dotted_path():
    duplicates = find_duplicate_keys("budget:\n  max_attempts: 1\n  max_attempts: 2\n")
    assert [d.path for d in duplicates] == ["budget.max_attempts"]
    assert (duplicates[0].line, duplicates[0].first_line) == (3, 2)


def test_duplicate_inside_list_item_reports_index():
    text = "artifacts:\n  - id: a\n    note: one\n    note: two\n"
    assert [d.path for d in find_duplicate_keys(text)] == ["artifacts[0].note"]


def test_duplicate_in_second_document_is_found():
    text = "id: a\n---\nid: b\nid: c\n"
    duplicates = find_duplicate_keys(text)
    assert [d.path for d in duplicates] == ["id"]
    assert duplicates[0].line == 4


def test_identical_values_are_still_a_duplicate():
    duplicates = find_duplicate_keys("status: active\nstatus: active\n")
    assert len(duplicates) == 1


def test_unparseable_yaml_is_not_reported_as_a_duplicate():
    assert find_duplicate_keys("a:\n- b\n c: [\n") == []


def test_sequence_root_is_walked():
    assert [d.path for d in find_duplicate_keys("- a: 1\n  a: 2\n")] == ["[0].a"]


@pytest.mark.parametrize(
    ("text", "first", "second"),
    [
        ("yes: 1\ntrue: 2\n", "yes", "true"),
        ("1: a\n0x1: b\n", "1", "0x1"),
        ("~: a\nnull: b\n", "~", "null"),
    ],
    ids=["bool", "int", "null"],
)
def test_resolver_equivalent_keys_are_duplicates(text: str, first: str, second: str):
    duplicates = find_duplicate_keys(text)
    assert len(duplicates) == 1
    assert duplicates[0].key == second
    assert duplicates[0].first_key == first
    assert f"as {first!r}" in duplicates[0].message()


def test_tag_distinct_keys_are_not_duplicates():
    assert find_duplicate_keys("1: a\n!!str 1: b\n") == []


def test_duplicate_inside_an_anchor_is_reported_once():
    text = "a: &x\n  k: 1\n  k: 2\nb: *x\n"
    assert [d.path for d in find_duplicate_keys(text)] == ["a.k"]


def test_two_literal_merge_keys_are_duplicates():
    text = "a: &x {k: 1}\nb: &y {k: 2}\nm:\n  <<: *x\n  <<: *y\n"
    assert [d.path for d in find_duplicate_keys(text)] == ["m.<<"]


def test_msn_2026_0023_has_no_duplicate_terminal_reason():
    path = REPO_ROOT / "missions/completed/msn-2026-0023.yaml"
    assert find_duplicate_keys(path.read_text(encoding="utf-8")) == []


def _run_tool(root: Path, *extra: str) -> subprocess.CompletedProcess:
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
    return subprocess.run(
        [sys.executable, str(TOOL), "--root", str(root), *extra],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )


def _write_mission(root: Path, extra: str) -> Path:
    path = root / "missions" / "pending" / "msn-2026-0001.yaml"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(ENVELOPE + extra, encoding="utf-8")
    return path


def _write_baseline(root: Path, entries: list[tuple[str, str, str, int]]) -> Path:
    path = root / "baseline.yaml"
    lines = ["baseline:"]
    for file, duplicate_path, key, count in entries:
        lines.extend(
            [
                f"  - file: {file}",
                f"    path: {duplicate_path}",
                f"    key: {key}",
                f"    count: {count}",
                "    reason: test fixture",
            ]
        )
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return path


PINNED = (
    "missions/pending/msn-2026-0001.yaml",
    "terminal_reason",
    "terminal_reason",
    1,
)
THREE_OCCURRENCES = "terminal_reason: a\nterminal_reason: b\nterminal_reason: c\n"


def test_tool_rejects_a_duplicate_key(tmp_path: Path):
    _write_mission(tmp_path, "terminal_reason: real\nterminal_reason: null\n")
    proc = _run_tool(tmp_path)
    assert proc.returncode == 1, proc.stdout + proc.stderr
    assert "duplicate mapping key 'terminal_reason'" in proc.stdout
    assert "missions/pending/msn-2026-0001.yaml" in proc.stdout.replace("\\", "/")


def test_tool_accepts_the_same_document_without_the_duplicate(tmp_path: Path):
    _write_mission(tmp_path, "terminal_reason: real\n")
    proc = _run_tool(tmp_path)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "no duplicate scalar mapping keys" in proc.stdout


def test_new_duplicate_in_a_baselined_file_fails(tmp_path: Path):
    _write_mission(
        tmp_path,
        "terminal_reason: real\nterminal_reason: null\n"
        "blocked_reason: first\nblocked_reason: second\n",
    )
    baseline = _write_baseline(tmp_path, [PINNED])
    proc = _run_tool(tmp_path, "--baseline", str(baseline))
    assert proc.returncode == 1, proc.stdout + proc.stderr
    assert "known duplicate deferred" in proc.stdout
    assert "duplicate mapping key 'terminal_reason'" in proc.stdout
    assert "duplicate mapping key 'blocked_reason'" in proc.stdout
    assert "1 problem(s)" in proc.stdout


def test_baselined_duplicate_passes_in_default_mode(tmp_path: Path):
    _write_mission(tmp_path, "terminal_reason: real\nterminal_reason: null\n")
    baseline = _write_baseline(tmp_path, [PINNED])
    proc = _run_tool(tmp_path, "--baseline", str(baseline))
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "known duplicate deferred" in proc.stdout
    assert "1 known duplicate key(s) deferred" in proc.stdout
    assert "no duplicate scalar mapping keys outside the baseline" in proc.stdout


def test_third_occurrence_at_a_pinned_path_fails(tmp_path: Path):
    _write_mission(tmp_path, THREE_OCCURRENCES)
    baseline = _write_baseline(tmp_path, [PINNED])
    proc = _run_tool(tmp_path, "--baseline", str(baseline))
    assert proc.returncode == 1, proc.stdout + proc.stderr
    assert "known duplicate deferred" in proc.stdout
    assert "1 known duplicate key(s) deferred" in proc.stdout
    assert "exceed the pinned count of 1" in proc.stdout
    assert "1 problem(s)" in proc.stdout


def test_pinned_count_covers_exact_occurrences(tmp_path: Path):
    _write_mission(tmp_path, THREE_OCCURRENCES)
    baseline = _write_baseline(tmp_path, [(PINNED[0], PINNED[1], PINNED[2], 2)])
    proc = _run_tool(tmp_path, "--baseline", str(baseline))
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "2 known duplicate key(s) deferred" in proc.stdout
    assert "no duplicate scalar mapping keys outside the baseline" in proc.stdout


def test_strict_fails_on_a_baselined_duplicate(tmp_path: Path):
    _write_mission(tmp_path, "terminal_reason: real\nterminal_reason: null\n")
    baseline = _write_baseline(tmp_path, [PINNED])
    proc = _run_tool(tmp_path, "--strict", "--baseline", str(baseline))
    assert proc.returncode == 1, proc.stdout + proc.stderr
    assert "known duplicate deferred" not in proc.stdout
    assert "duplicate mapping key 'terminal_reason'" in proc.stdout


def test_strict_does_not_need_a_baseline(tmp_path: Path):
    _write_mission(tmp_path, "terminal_reason: real\n")
    proc = _run_tool(tmp_path, "--strict", "--baseline", str(tmp_path / "missing.yaml"))
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "no duplicate scalar mapping keys" in proc.stdout


def test_missing_baseline_fails_closed(tmp_path: Path):
    _write_mission(tmp_path, "terminal_reason: real\n")
    proc = _run_tool(tmp_path, "--baseline", str(tmp_path / "missing.yaml"))
    assert proc.returncode == 2, proc.stdout + proc.stderr
    assert "cannot read duplicate-key baseline" in proc.stderr
    assert "refusing to lint" in proc.stderr


@pytest.mark.parametrize(
    "content",
    [
        "other: []\n",
        "baseline: not-a-list\n",
        "baseline:\n  - just-a-string\n",
        "baseline:\n  - {file: f.yaml, path: p, key: k, count: 1}\n",
        "baseline:\n  - {file: f.yaml, path: p, key: k, reason: r}\n",
        "baseline:\n  - {file: f.yaml, path: p, key: k, count: 0, reason: r}\n",
        "baseline:\n  - {file: f.yaml, path: p, key: k, count: true, reason: r}\n",
        "baseline: [\n",
        (
            "baseline:\n"
            "  - {file: f.yaml, path: p, key: k, count: 1, reason: r}\n"
            "  - {file: f.yaml, path: p, key: k, count: 1, reason: r}\n"
        ),
        (
            "baseline:\n"
            "  - {file: f.yaml, path: p, key: k, count: 1, reason: r}\n"
            "baseline:\n"
            "  - {file: g.yaml, path: q, key: q, count: 1, reason: r}\n"
        ),
    ],
    ids=["no-baseline-key", "not-a-list", "entry-not-mapping", "missing-reason",
         "missing-count", "zero-count", "bool-count", "invalid-yaml",
         "repeated-entry", "duplicate-baseline-key"],
)
def test_malformed_baseline_fails_closed(tmp_path: Path, content: str):
    _write_mission(tmp_path, "terminal_reason: real\n")
    baseline = tmp_path / "bad-baseline.yaml"
    baseline.write_text(content, encoding="utf-8")
    proc = _run_tool(tmp_path, "--baseline", str(baseline))
    assert proc.returncode == 2, proc.stdout + proc.stderr
    assert "duplicate-key baseline" in proc.stderr
    assert "refusing to lint" in proc.stderr
