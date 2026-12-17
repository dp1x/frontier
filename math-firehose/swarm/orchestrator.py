"""Track B: Parallel Proof Orchestrator for Phase 7 Math Firehose.

EasyProver-style pattern enforced here:

    decompose -> check failures -> dispatch strategies -> static lint
    -> CI on GitHub -> receipt only after CI passes

This module never calls lefttosolve APIs, never leases work from a desk,
and never runs local Lean/lake builds.  Verification happens by pushing a
``firehose/<id>`` branch for GitHub Actions.

Static lint is delegated to the shared linter built in parallel:

    python math-firehose/lint.py FILE...

exiting 1 when banned tokens are found.  ``lint_candidate`` calls it via
subprocess (path relative to the repo root) and degrades to exit code 2
with a clear message when the linter is missing.

CLI exit codes:
    0  success
    1  runtime error (e.g. swarm registration-cap RuntimeError)
    2  validation / argparse error, or lint.py missing/not runnable

Python standard library only.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from datetime import UTC, datetime
from pathlib import Path

__all__ = [
    "Swarm",
    "candidate_branch",
    "lint_candidate",
    "write_receipt",
]

CAP_BYTES = 3 * 1024 * 1024 * 1024  # 3 GiB: keep R: scratch below this (parent fix)
_DEFAULT_SCRATCH = r"R:\firehose"
_REQUIRED_FAILURE_KEYS = ("target", "strategy", "breaks_at")


def _now_iso() -> str:
    return datetime.now(UTC).isoformat()


def _sanitize_agent_id(agent_id) -> str:
    """Reject anything outside [A-Za-z0-9_-] and any path traversal."""
    if not isinstance(agent_id, str) or not agent_id:
        raise ValueError(f"invalid agent id: {agent_id!r}")
    if "/" in agent_id or "\\" in agent_id or ".." in agent_id:
        raise ValueError(f"invalid agent id: {agent_id!r}")
    if not re.fullmatch(r"[A-Za-z0-9_-]+", agent_id):
        raise ValueError(f"invalid agent id: {agent_id!r}")
    return agent_id


def _sanitize_problem_id(problem_id) -> str:
    """Strip path separators / unsafe chars from a problem/target id."""
    if problem_id is None:
        raise ValueError("problem id must not be empty")
    s = str(problem_id).strip()
    if not s:
        raise ValueError("problem id must not be empty")
    s = s.replace("\\", "/").replace("/", "-")
    s = re.sub(r"[^A-Za-z0-9._-]", "-", s)
    while ".." in s:
        s = s.replace("..", "-")
    s = s.strip("-.")
    if not s:
        raise ValueError("problem id must not be empty after sanitization")
    return s


def _candidate_branch_impl(problem_id) -> str:
    return f"firehose/{_sanitize_problem_id(problem_id)}"


def candidate_branch(problem_id) -> str:
    """Return ``firehose/<sanitized problem_id>`` (module-level helper)."""
    return _candidate_branch_impl(problem_id)


def _dir_size_bytes(path: Path) -> int:
    if not path.exists():
        return 0
    total = 0
    for p in path.rglob("*"):
        try:
            if p.is_file():
                total += p.stat().st_size
        except OSError:
            continue
    return total


def _lint_candidate_impl(path, repo_root="."):
    lint_path = Path(repo_root) / "math-firehose" / "lint.py"
    if not lint_path.is_file():
        return (2, f"lint.py not found: {lint_path}")
    try:
        result = subprocess.run(
            [sys.executable, str(lint_path), str(path)],
            capture_output=True,
            text=True,
            timeout=120,
        )
    except subprocess.TimeoutExpired:
        return (2, f"lint.py timed out: {lint_path}")
    except OSError as exc:
        return (2, f"lint.py could not be run: {exc}")
    output = (result.stdout or "") + (result.stderr or "")
    return (result.returncode, output)


def lint_candidate(path, repo_root="."):
    """Run the shared static linter on ``path``; see ``Swarm.lint_candidate``."""
    return _lint_candidate_impl(path, repo_root=repo_root)


def _write_receipt_impl(dir_path, record):
    if not isinstance(record, dict):
        raise ValueError("receipt record must be a dict")
    if record.get("ci_status") != "pass":
        raise ValueError(
            "refusing to write receipt: ci_status must be 'pass' "
            "(no receipt before CI passes)"
        )
    ci_url = record.get("ci_url")
    if not isinstance(ci_url, str) or not ci_url.strip():
        raise ValueError(
            "refusing to write receipt: ci_url is required "
            "(no receipt before CI passes)"
        )
    target = record.get("target")
    if target is None or not str(target).strip():
        raise ValueError("receipt record requires a non-empty 'target'")
    safe_target = _sanitize_problem_id(target)
    out_dir = Path(dir_path)
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / f"{safe_target}.json"
    out_path.write_text(
        json.dumps(record, indent=2) + "\n", encoding="utf-8"
    )
    return out_path


def write_receipt(dir_path, record):
    """Write ``<target>.json`` receipt only after CI passes.

    Raises ValueError unless ``record`` has ``ci_status == "pass"`` and a
    non-empty ``ci_url`` (and a ``target``).  Record fields pass through
    unchanged.  Returns the written ``Path``.
    """
    return _write_receipt_impl(dir_path, record)


class Swarm:
    """Parallel proof orchestrator: agent registry, scratch, ledger, plan."""

    CAP_BYTES = CAP_BYTES

    def __init__(
        self,
        repo_root=".",
        scratch_root=None,
        ledger_path=None,
        max_concurrent=20,
    ):
        if (
            not isinstance(max_concurrent, int)
            or isinstance(max_concurrent, bool)
            or max_concurrent > 20
            or max_concurrent < 1
        ):
            raise ValueError(
                "max_concurrent must be an integer between 1 and 20"
            )
        self.repo_root = Path(repo_root)
        if scratch_root is not None:
            self.scratch_root = Path(scratch_root)
        else:
            self.scratch_root = Path(
                os.environ.get("FIREHOSE_SCRATCH") or _DEFAULT_SCRATCH
            )
        if ledger_path is not None:
            self.ledger_path = Path(ledger_path)
        else:
            self.ledger_path = (
                self.repo_root
                / "math-firehose"
                / "ledgers"
                / "failures.jsonl"
            )
        self.max_concurrent = max_concurrent
        self.cap_bytes = CAP_BYTES
        self.active_agents: set[str] = set()

    # -- agent registry -------------------------------------------------

    def register_agent(self, agent_id):
        agent_id = _sanitize_agent_id(agent_id)
        if agent_id in self.active_agents:
            raise RuntimeError(f"agent already registered: {agent_id!r}")
        if len(self.active_agents) >= self.max_concurrent:
            raise RuntimeError(
                f"cannot register agent {agent_id!r}: "
                f"max_concurrent={self.max_concurrent} reached"
            )
        self.active_agents.add(agent_id)
        return agent_id

    def unregister(self, agent_id):
        was_present = agent_id in self.active_agents
        self.active_agents.discard(agent_id)
        return was_present

    # -- scratch ---------------------------------------------------------

    def agent_scratch(self, agent_id) -> Path:
        return self.scratch_root / "agents" / _sanitize_agent_id(agent_id)

    def create_agent_scratch(self, agent_id) -> Path:
        path = self.agent_scratch(agent_id)
        path.mkdir(parents=True, exist_ok=True)
        return path

    def mark_done(self, agent_id) -> Path:
        path = self.create_agent_scratch(agent_id)
        done_path = path / "done.json"
        done_path.write_text(
            json.dumps(
                {"agent_id": agent_id, "finished_at": _now_iso()}, indent=2
            )
            + "\n",
            encoding="utf-8",
        )
        return done_path

    def _agents_root(self) -> Path:
        return self.scratch_root / "agents"

    def scratch_usage_bytes(self) -> int:
        return _dir_size_bytes(self._agents_root())

    def usage_report(self) -> dict:
        total = self.scratch_usage_bytes()
        agents = []
        root = self._agents_root()
        if root.is_dir():
            for entry in sorted(root.iterdir(), key=lambda p: p.name):
                if not entry.is_dir():
                    continue
                agents.append(
                    {
                        "id": entry.name,
                        "bytes": _dir_size_bytes(entry),
                        "done": (entry / "done.json").is_file(),
                    }
                )
        return {
            "bytes": total,
            "mib": total / (1024 * 1024),
            "cap_bytes": CAP_BYTES,
            "over_cap": total > CAP_BYTES,
            "agents": agents,
        }

    def prune_finished(self, dry_run=False) -> list:
        """Prune only agent dirs containing done.json.

        Unmarked dirs are never deleted.  With ``dry_run`` nothing is
        deleted; the returned ids are those that would be pruned.
        """
        root = self._agents_root()
        pruned = []
        if not root.is_dir():
            return pruned
        for entry in sorted(root.iterdir(), key=lambda p: p.name):
            if not entry.is_dir():
                continue
            if not (entry / "done.json").is_file():
                continue
            pruned.append(entry.name)
            if not dry_run:
                shutil.rmtree(entry)
                self.active_agents.discard(entry.name)
        return pruned

    # -- failures ledger --------------------------------------------------

    def append_failure(self, record: dict) -> dict:
        if not isinstance(record, dict):
            raise ValueError("failure record must be a dict")
        missing = [
            key
            for key in _REQUIRED_FAILURE_KEYS
            if key not in record
            or record[key] is None
            or (isinstance(record[key], str) and not record[key].strip())
        ]
        if missing:
            raise ValueError(
                "failure record missing required keys: " + ", ".join(missing)
            )
        stored = dict(record)
        if stored.get("ts") is None:
            stored["ts"] = _now_iso()
        self.ledger_path.parent.mkdir(parents=True, exist_ok=True)
        with self.ledger_path.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(stored) + "\n")
        return stored

    def read_failures(self, target=None) -> list:
        if not self.ledger_path.is_file():
            return []
        seen = set()
        failures = []
        for line in self.ledger_path.read_text(
            encoding="utf-8"
        ).splitlines():
            line = line.strip()
            if not line:
                continue
            try:
                record = json.loads(line)
            except json.JSONDecodeError:
                continue
            if not isinstance(record, dict):
                continue
            if target is not None and record.get("target") != target:
                continue
            key = (
                record.get("target"),
                record.get("strategy"),
                record.get("breaks_at"),
            )
            if key in seen:
                continue
            seen.add(key)
            failures.append(record)
        return failures

    def failures_for(self, target) -> list:
        return self.read_failures(target)

    # -- branches, plan, lint, receipt ------------------------------------

    @staticmethod
    def candidate_branch(problem_id) -> str:
        return _candidate_branch_impl(problem_id)

    def plan(self, target) -> dict:
        branch = _candidate_branch_impl(target)
        known_failures = len(self.failures_for(target))
        steps = [
            "1. Decompose the target into helper lemmas and a proof sketch "
            "before dispatch.",
            "2. Check failures ledger for prior attempts on this target "
            "(local ledger; wiki /api/failures is an external equivalent "
            "and is not called here).",
            "3. Dispatch strategies in parallel across registered swarm "
            "agents, respecting max_concurrent.",
            "4. Static lint candidates with math-firehose/lint.py "
            "(subprocess, banned-token check) before any push.",
            f"5. Push branch {branch} for GitHub Actions verification; "
            "never local parallel lake builds.",
            "6. Emit receipt only after CI passes (ci_status == 'pass' "
            "with ci_url); no receipt before CI passes.",
        ]
        return {
            "target": target,
            "steps": steps,
            "known_failures": known_failures,
        }

    def lint_candidate(self, path):
        return _lint_candidate_impl(path, repo_root=self.repo_root)

    @staticmethod
    def write_receipt(dir_path, record):
        return _write_receipt_impl(dir_path, record)


# -- CLI -------------------------------------------------------------------


def _build_parser() -> argparse.ArgumentParser:
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--repo-root", default=".")
    common.add_argument("--scratch-root", default=None)
    common.add_argument("--ledger-path", default=None)

    parser = argparse.ArgumentParser(
        prog="orchestrator.py",
        description=(
            "Phase 7 Math Firehose parallel proof orchestrator. "
            "Pattern: decompose -> check failures -> dispatch -> static "
            "lint -> GitHub Actions CI -> receipt only after CI passes."
        ),
        epilog=(
            "Exit codes: 0 success; 1 runtime error; "
            "2 validation/argparse error or lint.py missing."
        ),
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_plan = sub.add_parser(
        "plan", parents=[common], help="print the ordered proof plan as JSON"
    )
    p_plan.add_argument("target")

    p_add = sub.add_parser(
        "ledger-add", parents=[common], help="append a failure record as JSON"
    )
    p_add.add_argument("target")
    p_add.add_argument("--strategy", required=True)
    p_add.add_argument("--breaks-at", required=True)
    p_add.add_argument("--kind", default=None)
    p_add.add_argument("--agent", default=None)
    p_add.add_argument("--model", default=None)
    p_add.add_argument("--lean-error", default=None)
    p_add.add_argument("--salvage", default=None)
    p_add.add_argument("--closeness", default=None)
    p_add.add_argument("--notes", default=None)

    p_list = sub.add_parser(
        "ledger-list",
        parents=[common],
        help="list deduplicated failures for a target as JSON",
    )
    p_list.add_argument("target")

    sub.add_parser(
        "usage", parents=[common], help="print scratch usage report as JSON"
    )

    p_prune = sub.add_parser(
        "prune",
        parents=[common],
        help="prune done-marked agent scratch dirs; print JSON",
    )
    p_prune.add_argument("--dry-run", action="store_true")

    return parser


def main(argv=None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    try:
        swarm = Swarm(
            repo_root=args.repo_root,
            scratch_root=args.scratch_root,
            ledger_path=args.ledger_path,
        )
        if args.command == "plan":
            print(json.dumps(swarm.plan(args.target), indent=2))
        elif args.command == "ledger-add":
            record = {
                "target": args.target,
                "strategy": args.strategy,
                "breaks_at": args.breaks_at,
            }
            for key in (
                "kind",
                "agent",
                "model",
                "lean_error",
                "salvage",
                "closeness",
                "notes",
            ):
                value = getattr(args, key)
                if value is not None:
                    record[key] = value
            print(json.dumps(swarm.append_failure(record), indent=2))
        elif args.command == "ledger-list":
            print(json.dumps(swarm.failures_for(args.target), indent=2))
        elif args.command == "usage":
            print(json.dumps(swarm.usage_report(), indent=2))
        elif args.command == "prune":
            pruned = swarm.prune_finished(dry_run=args.dry_run)
            print(
                json.dumps(
                    {"pruned": pruned, "dry_run": bool(args.dry_run)},
                    indent=2,
                )
            )
        else:  # pragma: no cover - argparse enforces the choices above
            parser.error(f"unknown command: {args.command}")
    except ValueError as exc:
        print(json.dumps({"error": str(exc)}), file=sys.stderr)
        return 2
    except RuntimeError as exc:
        print(json.dumps({"error": str(exc)}), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
