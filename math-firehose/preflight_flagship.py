#!/usr/bin/env python3
"""Automated local pre-push gate for standalone flagship Lean projects.

Usage:
    python math-firehose/preflight_flagship.py <slug> [--receipt path/to/prf.yaml]
        [--build-log path/to/build.log] [--comparator-log path/to/comparator.log]

Checks (zero Lean compilation):
  1. every file under flagship/<slug>/ is valid UTF-8 with no BOM or replacement
     character; Lean files contain no ASCII `?` (mojibake/corruption guard);
  2. every Solution/**/*.lean file has at most 300 lines;
  3. no banned token (sorry, admit, axiom, native_decide, unsafe, partial,
     implemented_by, extern, decide := true) occurs in Solution/;
  3b. static RSI scan over every Solution Lean file (comments stripped):
     deprecated v4.36.0 identifiers and Phase 43-44 CI traps are flagged with
     exact file:line:rule hits and counted as local_traps_caught; modules over
     260 lines are flagged (headroom before the 300-line hard limit).
     `--strict-lean` promotes deprecated-identifier hits to failures;
  4. Solution.lean contains a root-namespace `theorem` wrapper for every name in
     comparator.json's theorem_names;
  5. every `Solution/...lean` line-count entry in README.md matches the file on
     disk and every Solution module is covered by the README table;
  6. if --receipt is supplied, the YAML receipt has exactly the 18 expected
     top-level keys and exactly the 11 expected kernel_check keys;
  7. if --build-log / --comparator-log are supplied, parse raw CI facts
     (`Build completed successfully (N jobs).`, `checked N declarations`,
     `accepted N declarations`, exact `warning:` line counts, exported axiom
     set, and all six kernel acceptance lines) and fail if any documented
     number in README.md, MATHLIB_PR_FACTS.md, the prf receipt, or an optional
     VERIFICATION.json disagrees with the raw logs. VERIFICATION.json is also
     checked for required fields, log SHA-256 values, and < 5 KB size.
"""
from __future__ import annotations

import argparse
import hashlib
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
DEPRECATED_V436 = re.compile(
    r"\b(?:if_pos|if_neg|if_true|if_false|push_neg|ite_eq_left|ite_eq_right|le_or_lt)\b"
)
PHASE4344_TRAPS = [
    ("rw_sqrt_one", re.compile(r"rw\s*\[(?:←|<-)\s*Real\.sqrt_one")),
    ("field_simp_semicolon_ring", re.compile(r"field_simp[^\n]*;\s*ring")),
    ("finset_prod_le_prod_without_zero", re.compile(r"\bFinset\.prod_le_prod\b(?!₀)")),
    ("subst_h_hypothesis", re.compile(r"\bsubst\s+h[A-Za-z0-9_]*")),
    ("simpa_using_arith", re.compile(r"simpa\s+using.*(?:add|sub|mul|div)")),
]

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

ASSERTED_AXIOMS = {
    "propext", "Classical.choice", "Quot.sound", "sorryAx",
    "Lean.ofReduceBool", "Lean.trustCompiler",
}
KERNEL_NEEDLES = {
    "lean_paranoid": "Lean paranoid kernel accepts the solution",
    "lean4lean": "lean4lean kernel accepts the solution",
    "nanoda": "nanoda kernel accepts the solution",
    "con_leche": "con-leche kernel accepts the solution",
    "con_ron": "con-ron kernel accepts the solution",
    "lean_default": "Lean default kernel accepts the solution",
}
CLAIM_PATTERNS = {
    "build_jobs": r"lake build jobs:\s*([0-9][0-9,]*)",
    "comparator_solution_jobs": r"comparator Solution build jobs:\s*([0-9][0-9,]*)",
    "lean4lean_checked": r"lean4lean checked declarations:\s*([0-9][0-9,]*)",
    "con_leche_accepted": r"con-leche accepted declarations:\s*([0-9][0-9,]*)",
    "con_ron_accepted": r"con-ron accepted declarations:\s*([0-9][0-9,]*)",
    "build_warnings": r"build log warning lines:\s*([0-9][0-9,]*)",
    "comp_warnings": r"comparator log warning lines:\s*([0-9][0-9,]*)",
}
AXIOM_CLAIM_RE = re.compile(r"exported axioms:\s*([^\n]+)", re.IGNORECASE)
VF_REQUIRED = {
    "commit", "ci_run_id", "ci_run_url", "smoke_run_id", "lake_build_jobs",
    "comparator_solution_jobs", "lean4lean_checked", "con_leche_accepted",
    "con_ron_accepted", "warnings", "axioms", "build_log_sha256",
    "comparator_log_sha256", "absence_gate_summary",
}


def _num(s: str) -> int:
    return int(s.replace(",", ""))


def strip_lean_comments(text: str) -> str:
    """Blank out Lean line/block comments (including nested block comments)
    while preserving string literals and exact newline/character positions."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            continue
        if in_string:
            c = text[i]
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            else:
                if c == '"':
                    in_string = False
                i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            if j == -1:
                j = n
            out.append(" " * (j - i))
            i = j
            continue
        if text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
            continue
        c = text[i]
        if c == '"':
            in_string = True
        out.append(c)
        i += 1
    return "".join(out)


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_build_log(path: Path) -> dict:
    text = path.read_text(encoding="utf-8", errors="replace")
    jobs = [int(x) for x in re.findall(r"Build completed successfully \((\d+) jobs\)\.", text)]
    return {
        "jobs": jobs[-1] if jobs else None,
        "jobs_all": jobs,
        "warnings": len(re.findall(r"^warning:", text, re.MULTILINE)),
        "sha256": _sha256(path),
    }


def parse_comparator_log(path: Path) -> dict:
    text = path.read_text(encoding="utf-8", errors="replace")
    jobs_all = [int(x) for x in re.findall(r"Build completed successfully \((\d+) jobs\)\.", text)]
    sol_jobs = None
    idx = text.find("Building Solution")
    if idx != -1:
        m = re.search(r"Build completed successfully \((\d+) jobs\)\.", text[idx:])
        if m:
            sol_jobs = int(m.group(1))
    if sol_jobs is None and jobs_all:
        sol_jobs = jobs_all[-1]
    l4l = re.search(r"checked (\d+) declarations", text)
    cl = re.search(r"con-leche: accepted (\d+) declarations", text)
    cr = re.search(r"con-ron: accepted (\d+) declarations", text)
    exports = re.findall(r"^Exporting #\[(.*?)\] from Solution\s*$", text, re.MULTILINE)
    axioms = None
    if exports:
        names = [x.strip() for x in exports[-1].split(",")]
        axioms = sorted({n for n in names if n in ASSERTED_AXIOMS})
    kernels = {k: (needle in text) for k, needle in KERNEL_NEEDLES.items()}
    return {
        "challenge_and_solution_jobs": jobs_all,
        "solution_jobs": sol_jobs,
        "lean4lean_checked": int(l4l.group(1)) if l4l else None,
        "con_leche_accepted": int(cl.group(1)) if cl else None,
        "con_ron_accepted": int(cr.group(1)) if cr else None,
        "warnings": len(re.findall(r"^warning:", text, re.MULTILINE)),
        "axioms": axioms,
        "kernels": kernels,
        "solution_ok": "Your solution is okay!" in text,
        "sha256": _sha256(path),
    }


def parse_axiom_claim(raw: str) -> set[str]:
    raw = raw.strip()
    ticks = re.findall(r"`([^`]+)`", raw)
    if ticks:
        return {t.strip() for t in ticks if t.strip()}
    return {part.strip().strip("`") for part in raw.split(",") if part.strip()}


def check_claims(text: str, facts: dict[str, int | None], source: str,
                 require_all: bool) -> list[str]:
    problems: list[str] = []
    for key, pat in CLAIM_PATTERNS.items():
        matches = re.findall(pat, text, re.IGNORECASE)
        expected = facts.get(key)
        if expected is None:
            continue
        if not matches:
            if require_all:
                problems.append(f"{source}: missing claim for {key}")
            continue
        for raw in matches:
            got = _num(raw)
            if got != expected:
                problems.append(f"{source}: {key} says {got}, raw log has {expected}")
    axi_matches = AXIOM_CLAIM_RE.findall(text)
    expected_axioms = facts.get("axioms")
    if expected_axioms is not None:
        if not axi_matches:
            if require_all:
                problems.append(f"{source}: missing exported axioms claim")
        else:
            for raw in axi_matches:
                got_set = parse_axiom_claim(raw)
                if got_set != set(expected_axioms):
                    problems.append(
                        f"{source}: exported axioms says {sorted(got_set)}, "
                        f"raw log has {sorted(expected_axioms)}"
                    )
    return problems


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("slug")
    ap.add_argument("--receipt", default=None)
    ap.add_argument("--build-log", default=None)
    ap.add_argument("--comparator-log", default=None)
    ap.add_argument(
        "--strict-lean",
        action="store_true",
        help="fail on deprecated Lean v4.36.0 identifiers",
    )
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

    # 3b. static RSI scan: deprecated v4.36.0 identifiers, Phase 43-44 CI traps,
    #     and modules over 260 lines (headroom before the 300-line hard cap)
    deprecated_hits: list[str] = []
    trap_hits: list[str] = []
    long_module_hits: list[str] = []
    for p in all_sol_lean:
        rel = p.relative_to(base).as_posix()
        raw_text = p.read_text(encoding="utf-8")
        stripped = strip_lean_comments(raw_text)
        for m in DEPRECATED_V436.finditer(stripped):
            line = stripped.count("\n", 0, m.start()) + 1
            deprecated_hits.append(f"{rel}:{line}:deprecated_v436:{m.group(0)}")
        for rule, rx in PHASE4344_TRAPS:
            for m in rx.finditer(stripped):
                line = stripped.count("\n", 0, m.start()) + 1
                trap_hits.append(f"{rel}:{line}:{rule}:{m.group(0).strip()[:80]}")
        if p in sol_files and line_counts.get(rel, 0) > 260:
            long_module_hits.append(
                f"{rel}:1:module_gt_260_lines ({line_counts[rel]} lines)"
            )
    for hit in deprecated_hits:
        print(f"WARN  {hit}")
    for hit in trap_hits:
        print(f"WARN  {hit}")
    for hit in long_module_hits:
        print(f"WARN  {hit}")
    local_traps_caught = len(deprecated_hits) + len(trap_hits) + len(long_module_hits)
    print(
        "RSI local_traps_caught: "
        f"{local_traps_caught} "
        f"(deprecated={len(deprecated_hits)}, phase43_44_traps={len(trap_hits)}, "
        f"module_gt_260={len(long_module_hits)})"
    )
    if args.strict_lean and deprecated_hits:
        for hit in deprecated_hits:
            fail(f"deprecated v4.36.0 identifier ({hit})")
    if not local_traps_caught:
        ok("RSI static Lean scan: 0 deprecated identifiers, 0 Phase 43-44 traps, 0 modules > 260 lines")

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
    receipt_data = None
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
                    receipt_data = data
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

    # 7. optional raw CI log cross-checks (build log, comparator log, docs,
    #    receipt, VERIFICATION.json)
    if args.build_log or args.comparator_log:
        facts: dict[str, object] = {}
        log_facts: dict[str, int | None] = {}
        if args.build_log:
            bl = Path(args.build_log)
            if not bl.is_file():
                fail(f"build log not found: {bl}")
            else:
                b = parse_build_log(bl)
                facts["build"] = b
                log_facts["build_jobs"] = b["jobs"]
                log_facts["build_warnings"] = b["warnings"]
                if b["jobs"] is None:
                    fail(f"build log: no 'Build completed successfully (N jobs).' line in {bl}")
                else:
                    ok(f"build log: {b['jobs']} jobs, {b['warnings']} warning: lines, "
                       f"sha256={b['sha256'][:16]}...")
        if args.comparator_log:
            cl = Path(args.comparator_log)
            if not cl.is_file():
                fail(f"comparator log not found: {cl}")
            else:
                c = parse_comparator_log(cl)
                facts["comparator"] = c
                log_facts["comparator_solution_jobs"] = c["solution_jobs"]
                log_facts["lean4lean_checked"] = c["lean4lean_checked"]
                log_facts["con_leche_accepted"] = c["con_leche_accepted"]
                log_facts["con_ron_accepted"] = c["con_ron_accepted"]
                log_facts["comp_warnings"] = c["warnings"]
                log_facts["axioms"] = c["axioms"]
                missing = []
                if c["solution_jobs"] is None:
                    missing.append("solution build jobs")
                if c["lean4lean_checked"] is None:
                    missing.append("lean4lean checked count")
                if c["con_leche_accepted"] is None:
                    missing.append("con-leche accepted count")
                if c["con_ron_accepted"] is None:
                    missing.append("con-ron accepted count")
                if c["axioms"] is None:
                    missing.append("Solution export line")
                if not all(c["kernels"].values()) or not c["solution_ok"]:
                    missing.append("all six kernel acceptance lines + 'Your solution is okay!'")
                if missing:
                    fail(f"comparator log: missing {'; '.join(missing)}")
                else:
                    ok(f"comparator log: solution build {c['solution_jobs']} jobs, "
                       f"lean4lean checked {c['lean4lean_checked']}, "
                       f"con-leche accepted {c['con_leche_accepted']}, "
                       f"con-ron accepted {c['con_ron_accepted']}, "
                       f"{c['warnings']} warning: lines, axioms={c['axioms']}, "
                       f"all 6 kernels accept, sha256={c['sha256'][:16]}...")
                    if "sorryAx" in (c["axioms"] or []):
                        fail("comparator log: sorryAx appears in the exported axiom set")

        # README / MATHLIB_PR_FACTS claims (require all labelled numbers)
        for fname in ("README.md", "MATHLIB_PR_FACTS.md"):
            p = base / fname
            if not p.is_file():
                fail(f"{fname} missing for log cross-check")
                continue
            problems = check_claims(p.read_text(encoding="utf-8"), log_facts, fname, True)
            if problems:
                for msg in problems:
                    fail(msg)
            else:
                ok(f"{fname}: all labelled CI numbers match raw logs")

        # receipt numerical claims
        if receipt_data is not None:
            kc = receipt_data.get("kernel_check")
            if isinstance(kc, dict):
                probs = []
                if "comparator" in facts:
                    c = facts["comparator"]  # type: ignore[assignment]
                    if kc.get("warnings") != c["warnings"]:
                        probs.append(
                            f"warnings={kc.get('warnings')} != comparator log {c['warnings']}"
                        )
                    if kc.get("sorries") != 0:
                        probs.append(f"sorries={kc.get('sorries')} (expected 0)")
                    if kc.get("axioms_introduced") != 0:
                        probs.append(f"axioms_introduced={kc.get('axioms_introduced')} (expected 0)")
                    rec_axioms = kc.get("total_axioms_used") or []
                    if set(rec_axioms) != set(c["axioms"] or []):
                        probs.append(
                            f"total_axioms_used={sorted(set(rec_axioms))} != "
                            f"raw {sorted(set(c['axioms'] or []))}"
                        )
                    tail = str(kc.get("build_output_tail") or "")
                    checked = re.findall(r"checked (\d+) declarations", tail)
                    if not checked or any(int(x) != c["lean4lean_checked"] for x in checked):
                        probs.append(
                            f"build_output_tail checked counts {checked} != "
                            f"raw {c['lean4lean_checked']}"
                        )
                    cl_m = re.findall(r"con-leche:\s*accepted\s+(\d+)\s+declarations", tail)
                    cr_m = re.findall(r"con-ron:\s*accepted\s+(\d+)\s+declarations", tail)
                    if not cl_m or any(int(x) != c["con_leche_accepted"] for x in cl_m):
                        probs.append(
                            f"build_output_tail con-leche counts {cl_m} != raw {c['con_leche_accepted']}"
                        )
                    if not cr_m or any(int(x) != c["con_ron_accepted"] for x in cr_m):
                        probs.append(
                            f"build_output_tail con-ron counts {cr_m} != raw {c['con_ron_accepted']}"
                        )
                    for needle in KERNEL_NEEDLES.values():
                        if needle not in tail:
                            probs.append(f"build_output_tail missing kernel line: {needle!r}")
                # any labelled claims that appear in the receipt text must match
                raw_yaml = rp.read_text(encoding="utf-8")
                probs.extend(check_claims(raw_yaml, log_facts, "receipt", False))
                if probs:
                    for msg in probs:
                        fail("receipt vs logs: " + msg)
                else:
                    ok("receipt: numerical CI fields match raw logs")

        # optional durable VERIFICATION.json
        vf = base / "VERIFICATION.json"
        if vf.is_file():
            if vf.stat().st_size >= 5120:
                fail(f"VERIFICATION.json is {vf.stat().st_size} bytes (must be < 5 KB)")
            try:
                v = json.loads(vf.read_text(encoding="utf-8"))
            except Exception as exc:  # noqa: BLE001
                fail(f"VERIFICATION.json parse error: {exc}")
                v = None
            if isinstance(v, dict):
                probs = []
                missing_keys = sorted(VF_REQUIRED - set(v.keys()))
                if missing_keys:
                    probs.append(f"missing keys {missing_keys}")
                mapping = {
                    "lake_build_jobs": "build_jobs",
                    "comparator_solution_jobs": "comparator_solution_jobs",
                    "lean4lean_checked": "lean4lean_checked",
                    "con_leche_accepted": "con_leche_accepted",
                    "con_ron_accepted": "con_ron_accepted",
                }
                for vk, fk in mapping.items():
                    exp = log_facts.get(fk)
                    if exp is not None and v.get(vk) != exp:
                        probs.append(f"{vk}={v.get(vk)} != raw {exp}")
                if "comparator" in facts:
                    c = facts["comparator"]  # type: ignore[assignment]
                    w = v.get("warnings")
                    if isinstance(w, dict):
                        if w.get("build_log") != (facts.get("build") or {}).get("warnings"):
                            probs.append(
                                f"warnings.build_log={w.get('build_log')} != "
                                f"raw {(facts.get('build') or {}).get('warnings')}"
                            )
                        if w.get("comparator_log") != c["warnings"]:
                            probs.append(
                                f"warnings.comparator_log={w.get('comparator_log')} != raw {c['warnings']}"
                            )
                    elif w != c["warnings"]:
                        probs.append(f"warnings={w} != raw comparator {c['warnings']}")
                    if set(v.get("axioms") or []) != set(c["axioms"] or []):
                        probs.append(
                            f"axioms={sorted(set(v.get('axioms') or []))} != "
                            f"raw {sorted(set(c['axioms'] or []))}"
                        )
                    if v.get("comparator_log_sha256") != c["sha256"]:
                        probs.append("comparator_log_sha256 mismatch")
                if "build" in facts and v.get("build_log_sha256") != facts["build"]["sha256"]:  # type: ignore[index]
                    probs.append("build_log_sha256 mismatch")
                ags = v.get("absence_gate_summary")
                if not isinstance(ags, dict):
                    probs.append("absence_gate_summary is not an object")
                else:
                    if not ags.get("checked_at"):
                        probs.append("absence_gate_summary.checked_at missing")
                    srcs = ags.get("sources")
                    if not isinstance(srcs, list) or not srcs:
                        probs.append("absence_gate_summary.sources missing/empty")
                    else:
                        for s in srcs:
                            if not isinstance(s, dict) or not s.get("repo"):
                                probs.append("absence_gate_summary source missing repo")
                            elif "truncated" not in s:
                                probs.append(f"absence_gate_summary {s.get('repo')} missing truncated flag")
                if probs:
                    for msg in probs:
                        fail("VERIFICATION.json: " + msg)
                else:
                    ok("VERIFICATION.json: schema, numeric fields, and log SHA-256 values match")

    if failures:
        print(f"PREFLIGHT FAIL ({len(failures)} failure(s))")
        return 1
    print("PREFLIGHT PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
