#!/usr/bin/env python3
"""Automated local pre-push gate for standalone flagship Lean projects.

Usage:
    python math-firehose/preflight_flagship.py <slug> [--receipt path/to/prf.yaml]

Checks (zero Lean compilation):
  1. every file under flagship/<slug>/ is valid UTF-8 with no BOM or replacement
     character; Lean files contain no ASCII `?` (mojibake/corruption guard);
  2. every Solution/**/*.lean file has at most 300 lines;
  3. no banned token (sorry, admit, axiom, native_decide, unsafe, partial,
     implemented_by, extern, decide := true) occurs in Solution/;
  4. Solution.lean contains a root-namespace `theorem` wrapper for every name in
     comparator.json's theorem_names;
  5. every `Solution/...lean` line-count entry in README.md matches the file on
     disk and every Solution module is covered by the README table;
  6. if --receipt is supplied, the YAML receipt has exactly the 18 expected
     top-level keys and exactly the 11 expected kernel_check keys.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
FLAGSHIP = ROOT / "flagship"

BANNED = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern)\b"
    r"|decide\s*:=\s*true"
)

TOP_KEYS = {
    "id", "type", "status", "created_at", "updated_at", "summary",
    "epistemic_status", "provenance", "links", "title", "theorem_statements",
    "kernel_check", "spec_citations", "scope_disclosure", "reproducer",
    "follow_up", "disclosure", "limitations",
}
KERNEL_KEYS = {
    "toolchain", "toolchain_commit", "build_command", "build_log",
    "build_status", "build_output_tail", "sorries", "axioms_introduced",
    "total_axioms_used", "warnings", "warning_detail",
}
README_LINE_RE = re.compile(r"`(Solution/[^`]+?\.lean)`\s*\((\d+)\s+lines\)")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("slug")
    ap.add_argument("--receipt", default=None)
    args = ap.parse_args()

    base = FLAGSHIP / args.slug
    failures: list[str] = []
    notes: list[str] = []

    def ok(msg: str) -> None:
        print(f"OK   {msg}")

    def fail(msg: str) -> None:
        failures.append(msg)
        print(f"FAIL {msg}")

    if not base.is_dir():
        fail(f"theorem directory not found: {base}")
        print("PREFLIGHT FAIL")
        return 1

    # 1. UTF-8 / BOM / corruption
    checked = 0
    for p in sorted(base.rglob("*")):
        if not p.is_file():
            continue
        if ".lake" in p.parts or p.name.endswith(".log"):
            continue
        rel = p.relative_to(base).as_posix()
        raw = p.read_bytes()
        checked += 1
        if raw.startswith(b"\xef\xbb\xbf") or raw.startswith(b"\xff\xfe") or raw.startswith(b"\xfe\xff"):
            fail(f"BOM present in {rel}")
            continue
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            fail(f"invalid UTF-8 in {rel}: {exc}")
            continue
        if "\ufffd" in text:
            fail(f"replacement character U+FFFD in {rel}")
        if p.suffix == ".lean":
            for m in re.finditer(r"\?(?![A-Za-z0-9_'])", text):
                line = text.count("\n", 0, m.start()) + 1
                fail(
                    f"operator-position ASCII '?' in {rel}:{line} "
                    f"(possible mojibake/corruption; only ?hole is valid)"
                )
    if not failures:
        ok(f"UTF-8/BOM/corruption: {checked} files clean")

    # 2. Solution line counts <= 300
    sol_dir = base / "Solution"
    sol_files = sorted(sol_dir.rglob("*.lean")) if sol_dir.is_dir() else []
    root_sol = base / "Solution.lean"
    all_sol_lean = sorted(sol_files + ([root_sol] if root_sol.is_file() else []))
    line_counts: dict[str, int] = {}
    over = []
    for p in all_sol_lean:
        n = len(p.read_text(encoding="utf-8").splitlines())
        line_counts[p.relative_to(base).as_posix()] = n
        if n > 300:
            over.append(f"{p.relative_to(base).as_posix()} ({n} lines)")
    if over:
        fail("Solution module over 300 lines: " + ", ".join(over))
    else:
        ok(f"line counts <= 300: {len(all_sol_lean)} Solution Lean files")

    # 3. banned tokens in Solution/ (including root Solution.lean)
    banned_hits = []
    for p in all_sol_lean:
        text = p.read_text(encoding="utf-8")
        for m in BANNED.finditer(text):
            line = text.count("\n", 0, m.start()) + 1
            banned_hits.append(f"{p.relative_to(base).as_posix()}:{line}:{m.group(0)!r}")
    if banned_hits:
        fail("banned token(s) in Solution/: " + "; ".join(banned_hits[:20]))
    else:
        ok(f"zero banned tokens in Solution/ ({len(all_sol_lean)} files)")

    # 4. root-namespace theorem wrapper in Solution.lean
    comp_path = base / "comparator.json"
    if not comp_path.is_file():
        fail("comparator.json missing")
        theorem_names: list[str] = []
    else:
        try:
            comp = json.loads(comp_path.read_text(encoding="utf-8"))
            theorem_names = list(comp.get("theorem_names", []))
        except Exception as exc:  # noqa: BLE001
            fail(f"comparator.json unreadable: {exc}")
            theorem_names = []
    if not theorem_names:
        fail("comparator.json has no theorem_names")
    elif not root_sol.is_file():
        fail("Solution.lean missing")
    else:
        root_text = root_sol.read_text(encoding="utf-8")
        missing = []
        for name in theorem_names:
            if not re.search(rf"^theorem\s+{re.escape(name)}\b", root_text, flags=re.MULTILINE):
                missing.append(name)
        if missing:
            fail("root-namespace theorem wrapper missing in Solution.lean: " + ", ".join(missing))
        else:
            ok(f"root-namespace theorem wrapper(s) present in Solution.lean: {', '.join(theorem_names)}")

    # 5. README line-count table
    readme = base / "README.md"
    if not readme.is_file():
        fail("README.md missing")
    else:
        readme_text = readme.read_text(encoding="utf-8")
        entries = README_LINE_RE.findall(readme_text)
        seen: set[str] = set()
        mismatch = []
        for relpath, claimed_s in entries:
            seen.add(relpath)
            claimed = int(claimed_s)
            target = base / relpath
            if not target.is_file():
                mismatch.append(f"{relpath}: listed in README but missing on disk")
                continue
            actual = len(target.read_text(encoding="utf-8").splitlines())
            if actual != claimed:
                mismatch.append(f"{relpath}: README says {claimed} lines, disk has {actual}")
        uncovered = sorted(set(line_counts) - {"Solution.lean"} - seen)
        if mismatch:
            fail("README line-count table mismatch: " + "; ".join(mismatch))
        elif uncovered:
            fail("Solution module(s) missing from README line-count table: " + ", ".join(uncovered))
        elif not entries:
            fail("README line-count table has no `Solution/...lean (N lines)` entries")
        else:
            ok(f"README line-count table matches disk ({len(entries)} modules)")

    # 6. receipt key schema
    if args.receipt:
        rp = Path(args.receipt)
        if not rp.is_file():
            fail(f"receipt not found: {rp}")
        else:
            try:
                import yaml  # type: ignore
            except ImportError:
                fail("PyYAML not installed; run preflight with the repository venv Python")
                yaml = None
            if yaml is not None:
                try:
                    data = yaml.safe_load(rp.read_text(encoding="utf-8"))
                except Exception as exc:  # noqa: BLE001
                    fail(f"receipt YAML parse error: {exc}")
                    data = None
                if isinstance(data, dict):
                    top = set(data.keys())
                    kc = data.get("kernel_check")
                    kc_keys = set(kc.keys()) if isinstance(kc, dict) else set()
                    problems = []
                    if top != TOP_KEYS or len(data) != 18:
                        problems.append(
                            f"top-level keys: got {len(data)} "
                            f"(missing={sorted(TOP_KEYS - top)}, extra={sorted(top - TOP_KEYS)})"
                        )
                    if not isinstance(kc, dict) or kc_keys != KERNEL_KEYS or len(kc_keys) != 11:
                        problems.append(
                            f"kernel_check keys: got {len(kc_keys)} "
                            f"(missing={sorted(KERNEL_KEYS - kc_keys)}, extra={sorted(kc_keys - KERNEL_KEYS)})"
                        )
                    if problems:
                        fail("receipt schema: " + "; ".join(problems))
                    else:
                        ok("receipt schema: exact 18 top-level keys and 11 kernel_check keys")
                elif data is not None:
                    fail("receipt YAML root is not a mapping")

    if failures:
        print(f"PREFLIGHT FAIL ({len(failures)} failure(s))")
        return 1
    print("PREFLIGHT PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
