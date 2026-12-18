"""Parse Lean compiler output into structured, machine-readable diagnostics.

The batch CI matrix (.github/workflows/math-firehose.yml) runs
``verify_candidate.py`` once per candidate and pipes its transcript through
this module, uploading ``<id>.diagnostics.json`` as a workflow artifact. The
loop driver (``ci_loop.py``) downloads those artifacts and routes each error
back to the candidate's prover.

Each diagnostic is::

    {"file": "submission-3.lean", "line": 12, "col": 8,
     "severity": "error", "error_type": "unknown_tactic",
     "message": "unknown tactic", "goal_state": "⊢ P ∧ Q"}

``goal_state`` is the goal block printed after the message (empty when Lean
printed none). ``error_type`` is the error code when Lean gives one, else a
stable classification of the message prefix.

Usage:
    python math-firehose/lean_diagnostics.py LOG [--json-out PATH] \
        [--candidate-id ID]
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

__all__ = ["DIAGNOSTIC_RE", "classify", "parse_lean_output", "main"]

DIAGNOSTIC_RE = re.compile(
    r"^(?P<file>.+?):(?P<line>\d+):(?P<col>\d+):\s*"
    r"(?P<severity>error|warning|info)"
    r"(?:\((?P<code>[^)]+)\))?:\s*(?P<message>.*)$"
)

# Ordered (prefix, label): first match wins.
_CLASSIFIERS = (
    ("unknown tactic", "unknown_tactic"),
    ("unknown identifier", "unknown_identifier"),
    ("unknown constant", "unknown_identifier"),
    ("unknown namespace", "unknown_namespace"),
    ("type mismatch", "type_mismatch"),
    ("application type mismatch", "application_type_mismatch"),
    ("function expected", "function_expected"),
    ("failed to synthesize", "instance_synthesis"),
    ("unsolved goals", "unsolved_goals"),
    ("linarith failed", "linarith_failed"),
    ("simp made no progress", "simp_no_progress"),
    ("no goals to be solved", "no_goals"),
    ("invalid 'rw'", "rewrite_failed"),
    ("did not find instance of the pattern", "rewrite_failed"),
    ("tactic 'exact' failed", "exact_failed"),
    ("expected token", "syntax_error"),
    ("unexpected token", "syntax_error"),
    ("unexpected end of input", "syntax_error"),
)


def classify(message: str, code: str | None = None) -> str:
    """Stable error type: the Lean code if present, else a message class."""
    if code:
        return code
    lowered = (message or "").lower()
    for prefix, label in _CLASSIFIERS:
        if lowered.startswith(prefix) or prefix in lowered:
            return label
    return "other"


def parse_lean_output(text: str) -> list[dict]:
    """All diagnostics in a Lean transcript, in order, with goal states."""
    lines = (text or "").splitlines()
    diagnostics: list[dict] = []
    current: dict | None = None
    goal_lines: list[str] = []

    def flush() -> None:
        nonlocal current, goal_lines
        if current is None:
            return
        # Drop audit lines the guard prints after a diagnostic (axiom reports,
        # the nonce) so they never masquerade as a goal state.
        kept = [
            line for line in goal_lines
            if not re.match(
                r"^\s*'.*' (?:depends on axioms|does not depend on any axioms)",
                line)
        ]
        block = "\n".join(kept).strip()
        # A goal state is the whole context block, but only if it has a goal.
        current["goal_state"] = block if "⊢" in block else ""
        diagnostics.append(current)
        current, goal_lines = None, []

    for line in lines:
        match = DIAGNOSTIC_RE.match(line)
        if match:
            flush()
            current = {
                "file": match.group("file").strip(),
                "line": int(match.group("line")),
                "col": int(match.group("col")),
                "severity": match.group("severity"),
                "error_type": classify(match.group("message"),
                                       match.group("code")),
                "message": match.group("message").strip(),
                "goal_state": "",
            }
            continue
        if current is not None:
            goal_lines.append(line)
    flush()
    return diagnostics


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Parse a Lean transcript into structured diagnostics.")
    parser.add_argument("log", help="Lean output log file")
    parser.add_argument("--json-out", default=None,
                        help="write the diagnostics list here")
    parser.add_argument("--candidate-id", default=None,
                        help="attach the firehose candidate id to each record")
    args = parser.parse_args(argv)
    try:
        text = Path(args.log).read_text(encoding="utf-8", errors="replace")
    except OSError as exc:
        print(f"lean_diagnostics: {exc}", file=sys.stderr)
        return 2
    diagnostics = parse_lean_output(text)
    if args.candidate_id:
        for diagnostic in diagnostics:
            diagnostic["candidate_id"] = args.candidate_id
    output = json.dumps(diagnostics, indent=2, ensure_ascii=False) + "\n"
    if args.json_out:
        Path(args.json_out).write_text(output, encoding="utf-8")
    else:
        print(output, end="")
    errors = sum(1 for d in diagnostics if d["severity"] == "error")
    print(f"{errors} error(s) / {len(diagnostics)} diagnostic(s)",
          file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
