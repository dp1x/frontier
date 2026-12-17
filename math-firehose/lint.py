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
    "simproc",
    "sorryAx",
    "attribute",
    "opaque",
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
    "reduceBool",
    "reduceNat",
)

_ID = r"A-Za-z0-9_'"


def _word_pattern(token: str) -> re.Pattern[str]:
    return re.compile(rf"(?<![{_ID}]){re.escape(token)}(?![{_ID}])")


# Each entry is (canonical token, pattern); a canonical token of None means
# "use the matched text" (for run_* commands, dbg* functions, debug options).
_PATTERNS: tuple[tuple[str | None, re.Pattern[str]], ...] = (
    *[(token, _word_pattern(token)) for token in _WORD_TOKENS],
    ("Elab.", re.compile(rf"(?<![{_ID}])Elab\s*\.")),
    (None, re.compile(rf"(?<![{_ID}])run_[A-Za-z_][A-Za-z0-9_]*")),
    (None, re.compile(rf"(?<![{_ID}])dbg[A-Za-z0-9_]*")),
    (None, re.compile(rf"(?<![{_ID}])[A-Za-z0-9_]*debug[A-Za-z0-9_]*")),
    (
        "decide := true",
        re.compile(rf"(?<![{_ID}])decide\s*:=\s*true(?![{_ID}])"),
    ),
)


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
