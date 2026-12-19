"""Verify exact-format OMA submissions against the pinned Lean project.

This is the firehose equivalent of upstream ``tools/check.sh``
(lefttosolve2/open-math-agents): a submission is compiled as the exact file
the upstream flow would submit (``theorem OMA.solution : type_of% @X``,
``OMA.disproof``, a step ``OMA.R_<x>.H<k>``, or a reduction
``reductions/<X>.R<n>.lean``), with the trusted ``#oma_guard`` statement guard
inserted after its imports and a ``#print axioms`` audit of the submitted
theorem only.

For each candidate:
  * metadata comes from ``<candidate>.meta.json`` when present, else is
    inferred from the file (see infer_meta);
  * ``OMAStatements`` / ``OMAReductions`` are staged from
    ``math-firehose/lean/oma/`` (stage_oma.py);
  * every non-Mathlib import is built with ``lake build``;
  * the guarded submission is compiled with ``lake lean`` (not
    ``lake env lean``: only ``lake lean`` applies the package's
    ``[leanOptions]`` from lakefile.toml);
  * the guard's ``OMA guard: ok`` must be printed before the secret audit
    nonce, and the theorem's axiom report must be within
    ``{propext, Classical.choice, Quot.sound}`` (check_axioms.py).

Usage:
    python math-firehose/lean/verify_candidate.py CANDIDATE [CANDIDATE ...]

Exit code 0 only if every candidate passes.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import secrets
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIREHOSE = HERE.parent
sys.path.insert(0, str(FIREHOSE))
sys.path.insert(0, str(HERE))

import check_axioms  # noqa: E402
import stage_oma  # noqa: E402

GUARD_PATH = HERE / "oma-guard" / "oma_guard.lean"
KINDS = ("proof", "disproof", "reduction")
BUILD_TIMEOUT = int(os.environ.get("FIREHOSE_BUILD_TIMEOUT", "1800"))
LEAN_TIMEOUT = int(os.environ.get("FIREHOSE_LEAN_TIMEOUT", "1800"))


@dataclass
class Meta:
    """Submission metadata (sidecar or inferred)."""

    problem: str = ""
    kind: str = "proof"
    theorem: str = "OMA.solution"
    target: str = ""
    hypotheses: list[str] = field(default_factory=list)


def header_imports(text: str) -> list[str]:
    """Import modules of the file header (comments skipped, first gap ends it)."""
    imports: list[str] = []
    in_block = False
    for line in text.splitlines():
        stripped = line.strip()
        if in_block:
            if "-/" in stripped:
                in_block = False
            continue
        if not stripped or stripped.startswith("--"):
            continue
        if stripped.startswith("/-"):
            if "-/" not in stripped:
                in_block = True
            continue
        match = re.match(r"import\s+(\S+)", stripped)
        if match:
            imports.append(match.group(1))
            continue
        break
    return imports


def infer_meta(text: str) -> Meta:
    """Infer the submission metadata from an exact-format file."""
    meta = Meta()
    namespace = re.search(r"(?m)^\s*namespace\s+(OMA\.R_[A-Za-z0-9_'.]+)", text)
    first_oma_theorem = re.search(
        r"(?m)^\s*theorem\s+(OMA\.[A-Za-z0-9_'.]+)", text
    )
    if re.search(r"(?m)^\s*theorem\s+OMA\.disproof\b", text):
        meta.kind = "disproof"
        meta.theorem = "OMA.disproof"
    elif namespace and re.search(r"(?m)^\s*theorem\s+main\b", text):
        meta.kind = "reduction"
        ns = namespace.group(1)
        meta.theorem = f"{ns}.main"
        meta.hypotheses = [
            f"{ns}.{name}"
            for name in re.findall(r"(?m)^\s*def\s+(H\d+)\s*:\s*Prop", text)
        ]
    elif first_oma_theorem:
        meta.theorem = first_oma_theorem.group(1)
    typed = re.search(r"type_of%\s*@\s*([A-Za-z0-9_.'«»]+)", text)
    if typed:
        meta.target = f"type_of% @{typed.group(1)}"
    else:
        step = re.search(
            r"theorem\s+OMA\.solution\s*:\s*([A-Za-z0-9_.'«»]+)", text
        )
        if step:
            meta.target = step.group(1)
    return meta


def load_meta(path: Path, text: str) -> tuple[Meta, str]:
    """Return (metadata, source) where source is 'sidecar' or 'inferred'."""
    inferred = infer_meta(text)
    sidecar = path.with_name(path.name + ".meta.json")
    if not sidecar.is_file():
        return inferred, "inferred"
    data = json.loads(sidecar.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"{sidecar}: metadata must be a JSON object")
    known = {name: data[name] for name in Meta.__dataclass_fields__ if name in data}
    meta = Meta(**known)
    if meta.kind not in KINDS:
        raise ValueError(f"{sidecar}: kind must be one of {KINDS}")
    if not meta.target:
        meta.target = inferred.target
    if not meta.theorem:
        meta.theorem = inferred.theorem
    return meta, "sidecar"


def guard_source() -> str:
    """The trusted guard command, without its own ``import Lean`` header."""
    text = GUARD_PATH.read_text(encoding="utf-8")
    return re.sub(r"\Aimport Lean\n", "", text, count=1).rstrip("\n")


def guard_command(meta: Meta) -> str:
    """The ``#oma_guard`` line for this submission."""
    target = meta.target.strip()
    if target.startswith("type_of% @"):
        target = "@" + target[len("type_of% @") :].strip()
    if not target:
        raise ValueError("no target: set 'target' in the sidecar metadata")
    return " ".join(
        ["#oma_guard", meta.kind, meta.theorem, target, *meta.hypotheses]
    )


def compose(text: str, meta: Meta, nonce: str) -> str:
    """Insert the guard after the imports and append the nonce + axiom audit."""
    lines = text.splitlines()
    insert_at = 0
    saw_import = False
    for index, line in enumerate(lines):
        stripped = line.strip()
        if re.match(r"import\s+\S+", stripped):
            insert_at = index + 1
            saw_import = True
        elif saw_import and stripped and not stripped.startswith("--"):
            break
    guarded = (
        lines[:insert_at]
        + guard_source().splitlines()
        + lines[insert_at:]
    )
    # The guard COMMAND runs at the end, after the submission's declarations
    # (as in upstream tools/check.sh): it checks OMA.solution / OMA.disproof /
    # the reduction's main, which must already be in the environment.
    guarded += [
        "",
        guard_command(meta),
        f'#print "{nonce}"',
        f"#print axioms _root_.{meta.theorem}",
    ]
    return "\n".join(guarded) + "\n"


def audit(
    transcript: str, meta: Meta, nonce: str
) -> list[str]:
    """Problems with a compiled submission transcript (empty = ok)."""
    problems: list[str] = []
    lines = transcript.splitlines()
    nonce_at = None
    for index, line in enumerate(lines):
        if nonce in line:
            nonce_at = index
    if nonce_at is None:
        return ["audit nonce not printed: the axiom report cannot be trusted"]
    if not any(
        line.strip() == "OMA guard: ok" for line in lines[:nonce_at]
    ):
        problems.append("the statement guard did not print 'OMA guard: ok'")
    problems.extend(
        check_axioms.check_transcript(
            "\n".join(lines[nonce_at + 1 :]), [meta.theorem]
        )
    )
    return problems


def run(
    command: list[str], cwd: Path, timeout: int
) -> subprocess.CompletedProcess[str]:
    """Run a command, capturing text output."""
    return subprocess.run(
        command,
        cwd=cwd,
        text=True,
        encoding="utf-8",
        errors="replace",
        capture_output=True,
        timeout=timeout,
    )


def check_candidate(
    candidate: Path, lean_dir: Path, index: int, logs: Path
) -> list[str]:
    """Stage-and-verify one candidate; return its problems."""
    try:
        text = candidate.read_text(encoding="utf-8")
    except OSError as exc:
        return [f"unreadable: {exc}"]
    try:
        meta, source = load_meta(candidate, text)
    except (ValueError, json.JSONDecodeError) as exc:
        return [f"bad metadata: {exc}"]
    problems: list[str] = []
    if not meta.target:
        problems.append("no target: add a sidecar with 'target'")
        return problems

    for module in header_imports(text):
        if module == "Mathlib" or module.startswith("Mathlib."):
            continue
        built = run(["lake", "build", module], lean_dir, BUILD_TIMEOUT)
        if built.returncode != 0:
            output = (built.stdout + built.stderr).strip().splitlines()
            keep = 200 if os.environ.get("FIREHOSE_DEBUG") else 8
            tail = output[-keep:]
            return [f"lake build {module} failed", *tail]

    nonce = "OMA_AUDIT_" + secrets.token_hex(8)
    out_dir = lean_dir / ".firehose-candidates"
    out_dir.mkdir(parents=True, exist_ok=True)
    submission = out_dir / f"submission-{index}.lean"
    submission.write_text(compose(text, meta, nonce), encoding="utf-8")

    proc = run(
        ["lake", "lean", str(submission.relative_to(lean_dir))],
        lean_dir,
        LEAN_TIMEOUT,
    )
    transcript = proc.stdout + proc.stderr
    log = logs / f"{candidate.stem}-{index}.log"
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(transcript, encoding="utf-8")
    print(f"--- {candidate} (metadata: {source}) ---")
    print(transcript.rstrip())
    if proc.returncode != 0:
        problems.append(f"lake lean exited {proc.returncode}")
    problems.extend(audit(transcript, meta, nonce))
    return problems


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("candidates", nargs="+", help="candidate .lean files")
    parser.add_argument(
        "--lean-dir",
        default=str(HERE),
        help="Lake project directory (default: math-firehose/lean)",
    )
    args = parser.parse_args(argv)
    lean_dir = Path(args.lean_dir).resolve()
    logs = FIREHOSE.parent / "firehose-logs"
    try:
        staged = stage_oma.stage(lean_dir)
    except OSError as exc:
        print(f"verify_candidate: staging failed: {exc}", file=sys.stderr)
        return 1
    for library, modules in staged.items():
        print(f"staged {library}: {', '.join(modules) or '(empty)'}")
    failed = 0
    for index, raw in enumerate(args.candidates, start=1):
        candidate = Path(raw)
        if not candidate.is_absolute():
            candidate = (Path.cwd() / candidate).resolve()
        problems = check_candidate(candidate, lean_dir, index, logs)
        if problems:
            failed += 1
            for problem in problems:
                print(f"FAIL {candidate}: {problem}", file=sys.stderr)
        else:
            print(f"PASS {candidate}")
    if failed:
        print(f"{failed} candidate(s) failed", file=sys.stderr)
        return 1
    print("all candidates passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
