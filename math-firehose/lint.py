"""Pre-filter lint for Lean candidate files.

This mirrors the LTS checker list in join.txt, section "THE RULES THE
CHECKER ENFORCES" item (d): no sorry/admit/axiom/native_decide and related
escape hatches, no macro/elaboration machinery, no #-commands, and no
double-quote character in code.

It is a pre-filter, not proof. Passing this lint only means no banned token
was found by a text scan; the Lean kernel check and the #print axioms gate
in .github/workflows/math-firehose.yml are the evidence checks, and neither
this module nor a green lint promotes anything.

Python 3.11 standard library only.

Comment stripping: `--` line comments and `/- ... -/` block comments are
blanked (keeping newlines, so line numbers are stable) before scanning.
Block comments nest, as in Lean. String literals are not treated specially:
double quotes are banned in code anyway, so a comment marker inside a
string literal may be misread -- that input is rejected regardless.
"""

from __future__ import annotations

import re
import sys
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Violation:
    path: str
    line: int
    token: str
    message: str


# Word tokens from join.txt item (d) and the task spec. Matched with
# identifier boundaries (letters, digits, underscore, prime) so that e.g.
# `sorry_free_lemma` does not flag `sorry`.
_WORD_TOKENS = (
    "sorry",
    "admit",
    "axiom",
    "axioms",
    "native_decide",
    "unsafe",
    "partial",
    "implemented_by",
    "extern",
    "macro",
    "syntax",
    "elab",
    "notation",
    "initialize",
    "builtin_initialize",
    "simproc",
    "sorryAx",
    "attribute",
    "opaque",
    "meta",
    "by_elab",
    "prefix",
    "postfix",
    "IO",
    "BaseIO",
    "EIO",
    "MessageData",
    "CoreM",
    "MetaM",
    "TacticM",
    "TermElabM",
    "CommandElabM",
    "MonadLog",
    "logMessage",
    "reduceBool",
    "reduceNat",
    "ofReduceBool",
    "ofReduceNat",
    "trustCompiler",
    "withOptions",
)

_ID = r"A-Za-z0-9_'"


def _word_pattern(token: str) -> re.Pattern[str]:
    return re.compile(rf"(?<![{_ID}]){re.escape(token)}(?![{_ID}])")


# Each entry is (canonical token, pattern); a canonical token of None means
# "use the matched text" (for run_* commands, dbg* functions, debug options).
# The word and prefix patterns mirror the BANNED list of upstream
# tools/lint.py (lefttosolve2/open-math-agents, main, fetched 2026-12-18):
# everything that could run code while the file compiles, plus the names of
# the meta/elaboration machinery. Kept stricter-or-equal to upstream.
_PATTERNS: tuple[tuple[str | None, re.Pattern[str]], ...] = (
    *[(token, _word_pattern(token)) for token in _WORD_TOKENS],
    ("Elab.", re.compile(rf"(?<![{_ID}])Elab\s*\.")),
    (None, re.compile(rf"(?<![{_ID}])run_[A-Za-z_][A-Za-z0-9_]*")),
    (None, re.compile(r"^run_[A-Za-z_][A-Za-z0-9_]*")),
    (None, re.compile(rf"(?<![{_ID}])dbg[A-Za-z0-9_]*")),
    (None, re.compile(rf"(?<![{_ID}])[A-Za-z0-9_]*debug[A-Za-z0-9_]*")),
    (None, re.compile(rf"(?<![{_ID}])macro[A-Za-z0-9_]*")),
    (None, re.compile(rf"(?<![{_ID}])syntax[A-Za-z0-9_]*")),
    (None, re.compile(rf"(?<![{_ID}])elab[A-Za-z0-9_]*")),
    (None, re.compile(rf"(?<![{_ID}])notation[A-Za-z0-9_]*")),
    (None, re.compile(rf"(?<![{_ID}])[a-z]?simproc[A-Za-z0-9_]*")),
    (None, re.compile(rf"(?<![{_ID}])register_[A-Za-z0-9_]*")),
    (None, re.compile(rf"(?<![{_ID}])addDecl[A-Za-z0-9_]*")),
    (None, re.compile(rf"(?<![{_ID}])skipKernel[A-Za-z0-9_]*")),
    (None, re.compile(rf"(?<![{_ID}])declare_[A-Za-z0-9_]*")),
    (None, re.compile(rf"(?<![{_ID}])unsafe[A-Za-z0-9_]*IO")),
    (None, re.compile(rf"(?<![{_ID}])infix[lr]?(?![{_ID}])")),
    (
        "Lean import",
        re.compile(rf"(?<![{_ID}])import\s+Lean(?![{_ID}.])"),
    ),
    (
        None,
        re.compile(
            rf"(?<![{_ID}])Lean\.(Elab|Meta|Compiler|Environment|IR|"
            rf"ofReduceBool|trustCompiler)"
        ),
    ),
    (
        None,
        re.compile(rf"(?<![{_ID}])export[^()\n]*«"),
    ),
    (
        None,
        re.compile(
            rf"(?<![{_ID}])export[^()\n]*\([^)\n]*"
            rf"(«|\b(solution|disproof|main)\b)"
        ),
    ),
    (
        None,
        re.compile(
            rf"(?<![{_ID}])(Repr|ToString|ToFormat)\s*\(?\s*"
            rf"((List|Array)\s*\(?\s*)?(Lean\.)?Name\b"
        ),
    ),
    (
        "decide := true",
        re.compile(rf"(?<![{_ID}])decide\s*:=\s*true(?![{_ID}])"),
    ),
    (
        None,
        re.compile(
            r"#(eval|print|check|reduce|exit|guard|help|lint|find|synth|where|"
            r"show|time|output|widget|html|norm_num|simp|conv|parse|test|explode|"
            r"long_names|search|loogle|leansearch|moogle|import|min_imports|"
            r"unused|sample|allow|define|stop|count_heartbeats|adaptation_note|"
            r"align|mathlib|tactic|kernel|compile|leanchecker|version|guard_msgs|"
            r"trans|redundant)[A-Za-z0-9_]*"
        ),
    ),
)


def _extra_violations(line: str) -> list[tuple[int, str, str]]:
    """Upstream-style rules that are not plain banned tokens.

    Returns ``(column, token, message)`` for attributes other than
    ``@[simp]`` / ``@[local simp]`` and for ``set_option`` lines other than
    numeric ``maxHeartbeats`` / ``maxRecDepth`` / ``synthInstance.*`` options
    used with ``in``. Mirrors upstream tools/lint.py ``shared_rules``.
    """
    found: list[tuple[int, str, str]] = []
    for match in re.finditer(r"@\[([^\]]*)\]", line):
        if match.group(1).strip() not in ("simp", "local simp"):
            found.append(
                (
                    match.start(),
                    f"@[{match.group(1)}]",
                    f"attribute @[{match.group(1)}] not allowed "
                    "(only @[simp], @[local simp])",
                )
            )
    for match in re.finditer(r"\bset_option\b(\s+([\w.]+)\s+(\S+)(\s+in\b)?)?", line):
        name = match.group(2) or ""
        value = match.group(3) or ""
        has_in = match.group(4)
        if name not in (
            "maxHeartbeats",
            "maxRecDepth",
            "synthInstance.maxHeartbeats",
            "synthInstance.maxSize",
        ) or not value.isdigit() or not has_in:
            found.append(
                (
                    match.start(),
                    f"set_option {name} {value}".strip(),
                    f"set_option {name} {value} not allowed (only numeric "
                    "maxHeartbeats/maxRecDepth/synthInstance.* with `in`)",
                )
            )
    return found


def _strip_comments(text: str) -> str:
    """Blank Lean comments, preserving newlines (and therefore line numbers)."""
    out: list[str] = []
    i = 0
    n = len(text)
    mode: str | None = None  # None, "line", or "block"
    depth = 0
    while i < n:
        if mode == "line":
            if text[i] == "\n":
                mode = None
                out.append("\n")
            else:
                out.append(" ")
            i += 1
        elif mode == "block":
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
                if depth == 0:
                    mode = None
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("--", i):
            mode = "line"
            out.append("  ")
            i += 2
        elif text.startswith("/-", i):
            mode = "block"
            depth = 1
            out.append("  ")
            i += 2
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def lint_text(text: str, path: str = "<memory>") -> list[Violation]:
    """Return banned-token violations in `text`, in file order."""
    stripped = _strip_comments(text)
    found: list[tuple[int, int, Violation]] = []
    for lineno, line in enumerate(stripped.splitlines(), start=1):
        if line.lstrip().startswith("#"):
            col = line.index("#")
            found.append(
                (
                    lineno,
                    col,
                    Violation(path, lineno, "#", "banned '#-command'"),
                )
            )
        for col, ch in enumerate(line):
            if ch == '"':
                found.append(
                    (
                        lineno,
                        col,
                        Violation(
                            path, lineno, "double-quote", "banned '\"' character"
                        ),
                    )
                )
        for canonical, pattern in _PATTERNS:
            for match in pattern.finditer(line):
                token = canonical if canonical is not None else match.group(0)
                found.append(
                    (
                        lineno,
                        match.start(),
                        Violation(path, lineno, token, f"banned '{token}'"),
                    )
                )
        for col, token, message in _extra_violations(line):
            found.append(
                (lineno, col, Violation(path, lineno, token, message))
            )
    found.sort(key=lambda item: (item[0], item[1]))
    return [violation for _, _, violation in found]


def lint_file(path: str | Path) -> list[Violation]:
    """Read `path` as UTF-8 and return its violations."""
    text = Path(path).read_text(encoding="utf-8")
    return lint_text(text, path=str(path))


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args:
        print("usage: python math-firehose/lint.py FILE [FILE...]", file=sys.stderr)
        return 2
    total = 0
    checked = 0
    had_error = False
    for arg in args:
        try:
            violations = lint_file(arg)
        except (OSError, UnicodeDecodeError) as exc:
            print(f"ERROR {arg}: {exc}", file=sys.stderr)
            had_error = True
            continue
        checked += 1
        for violation in violations:
            print(f"FAIL {violation.path}:{violation.line}: banned '{violation.token}'")
        total += len(violations)
    print(f"summary: {total} violation(s) in {checked} file(s) checked")
    if had_error:
        return 2
    return 1 if total else 0


if __name__ == "__main__":
    raise SystemExit(main())
