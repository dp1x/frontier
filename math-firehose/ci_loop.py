"""Closed-loop compiler-feedback driver (Phase 9).

One round is::

    write batch candidate files -> push firehose/batch-* branch
        -> GitHub Actions fans out one Linux runner per file
        -> download per-file diagnostics artifacts
        -> route each error back to that candidate's fixer
        -> next round (up to --rounds, default 4)

The generic loop (``run_loop``) is dependency-free and unit-testable; the
GitHub backend (``CiBackend``) shells out to ``git`` and ``gh`` and is only
used when the loop actually runs online.

Fixer contract
--------------
``--fixer-cmd`` is invoked once per failed candidate as::

    <fixer-cmd> <candidate-id> <candidate-path> <diagnostics-json>

and must print the full new candidate source to stdout (exit 0). An empty
stdout or a non-zero exit means "no fix": the candidate stays unresolved.
That command is where a prover subagent (or any local repair tool) plugs in.

Artifacts
---------
The workflow uploads, per shard, ``firehose-lean-<id>`` containing
``<id>.log`` (raw transcript), ``<id>.diagnostics.json``
(``lean_diagnostics.parse_lean_output``) and ``<id>.result.json``
(``{"candidate_id", "exit_code", "status"}``).

Usage
-----
    python math-firehose/ci_loop.py --candidates DIR --rounds 4 \
        --fixer-cmd "python my_fixer.py"
    python math-firehose/ci_loop.py --candidates DIR --dry-run
    python math-firehose/ci_loop.py --replay ROUND_DIR   # offline, no gh
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path

__all__ = [
    "RoundOutcome",
    "LoopResult",
    "run_loop",
    "parse_artifact_dir",
    "sanitize_id",
    "stage_batch",
    "CiBackend",
    "main",
]

MAX_CANDIDATES = 20


def sanitize_id(candidate_id: str) -> str:
    """Filesystem/artifact-safe candidate id (same shape as branch names)."""
    text = str(candidate_id).strip().replace("\\", "/").replace("/", "-")
    text = re.sub(r"[^A-Za-z0-9._-]", "-", text)
    while ".." in text:
        text = text.replace("..", "-")
    text = text.strip("-.")
    if not text:
        raise ValueError(f"candidate id sanitizes to empty: {candidate_id!r}")
    return text


@dataclass
class RoundOutcome:
    """Result of one verify round."""

    round_no: int
    run_id: int | None = None
    run_url: str = ""
    passed: list[str] = field(default_factory=list)
    failed: list[str] = field(default_factory=list)
    diagnostics: dict[str, list[dict]] = field(default_factory=dict)
    skipped: list[str] = field(default_factory=list)

    def to_dict(self) -> dict:
        return {
            "round": self.round_no,
            "run_id": self.run_id,
            "run_url": self.run_url,
            "passed": list(self.passed),
            "failed": list(self.failed),
            "skipped": list(self.skipped),
            "diagnostics": self.diagnostics,
        }


@dataclass
class LoopResult:
    """Final state of a multi-round loop."""

    rounds: list[RoundOutcome] = field(default_factory=list)
    winners: dict[str, str] = field(default_factory=dict)
    unresolved: dict[str, list[dict]] = field(default_factory=dict)

    def pass_rates(self) -> list[dict]:
        return [
            {
                "round": outcome.round_no,
                "passed": len(outcome.passed),
                "failed": len(outcome.failed),
                "of": len(outcome.passed) + len(outcome.failed),
            }
            for outcome in self.rounds
        ]

    def to_dict(self) -> dict:
        return {
            "pass_rates": self.pass_rates(),
            "winners": sorted(self.winners),
            "unresolved": {k: v for k, v in self.unresolved.items()},
            "rounds": [outcome.to_dict() for outcome in self.rounds],
        }


def run_loop(candidates: dict[str, str], verify_round, fix,
             rounds: int = 4, log=None) -> LoopResult:
    """Iteratively verify and repair candidates.

    ``candidates``: ``{candidate_id: lean_source}``.
    ``verify_round(pending, round_no)``: returns a ``RoundOutcome``.
    ``fix(candidate_id, diagnostics, round_no)``: returns new source or None.

    A candidate is retried only when the fixer produced *different* source;
    a no-op fix is recorded as unresolved instead of burning a round.
    """
    log = log or (lambda message: None)
    result = LoopResult()
    pending = dict(candidates)
    if rounds < 1:
        raise ValueError("rounds must be >= 1")
    for round_no in range(1, rounds + 1):
        if not pending:
            break
        outcome = verify_round(dict(pending), round_no)
        result.rounds.append(outcome)
        for candidate_id in outcome.passed:
            result.winners[candidate_id] = pending[candidate_id]
        next_pending: dict[str, str] = {}
        for candidate_id in outcome.failed:
            diagnostics = outcome.diagnostics.get(candidate_id) or []
            fixed = fix(candidate_id, diagnostics, round_no)
            if (isinstance(fixed, str) and fixed.strip()
                    and fixed != pending[candidate_id]):
                next_pending[candidate_id] = fixed
                log(f"round {round_no}: {candidate_id} repaired, rechecking")
            else:
                result.unresolved[candidate_id] = diagnostics
                log(f"round {round_no}: {candidate_id} unresolved")
        pending = next_pending
    for candidate_id, diagnostics in pending.items():
        result.unresolved.setdefault(candidate_id, diagnostics)
    return result


def parse_artifact_dir(download_dir) -> dict[str, dict]:
    """Read downloaded shard artifacts -> ``{id: {result, diagnostics, log}}``.

    Each artifact directory is searched recursively for
    ``<id>.result.json``, ``<id>.diagnostics.json`` and ``<id>.log``.
    """
    root = Path(download_dir)
    found: dict[str, dict] = {}
    if not root.is_dir():
        return found
    for path in root.rglob("*.result.json"):
        candidate_id = path.name[: -len(".result.json")]
        try:
            result = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            result = {}
        found.setdefault(candidate_id, {})["result"] = result
    for path in root.rglob("*.diagnostics.json"):
        candidate_id = path.name[: -len(".diagnostics.json")]
        try:
            diagnostics = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            diagnostics = []
        if not isinstance(diagnostics, list):
            diagnostics = []
        found.setdefault(candidate_id, {})["diagnostics"] = diagnostics
    for path in root.rglob("*.log"):
        candidate_id = path.name[: -len(".log")]
        entry = found.setdefault(candidate_id, {})
        try:
            entry["log"] = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            entry["log"] = ""
    return found


def stage_batch(batch_dir, candidates: dict[str, Path], max_candidates: int = MAX_CANDIDATES
                ) -> list[Path]:
    """Copy candidate sources (+ meta sidecars) into ``batch_dir``.

    Returns the staged ``.lean`` paths. Raises ValueError above the cap.
    """
    if len(candidates) > max_candidates:
        raise ValueError(
            f"{len(candidates)} candidates exceed the {max_candidates}-runner cap")
    out = Path(batch_dir)
    out.mkdir(parents=True, exist_ok=True)
    staged = []
    for candidate_id, source in candidates.items():
        safe = sanitize_id(candidate_id)
        source = Path(source)
        text = source.read_text(encoding="utf-8")
        dest = out / f"{safe}.lean"
        dest.write_text(text, encoding="utf-8")
        sidecar = source.with_name(source.name + ".meta.json")
        if sidecar.is_file():
            (out / f"{safe}.lean.meta.json").write_text(
                sidecar.read_text(encoding="utf-8"), encoding="utf-8")
        staged.append(dest)
    return staged


class CiBackend:
    """GitHub Actions backend: worktree -> commit -> push -> watch -> download.

    All git work happens in a throwaway ``git worktree`` so the caller's
    working tree (and uncommitted changes) are never touched.
    """

    def __init__(self, repo_root=".", remote="origin",
                 workflow="math-firehose.yml",
                 branch_prefix="firehose/batch", worktree_root=None,
                 gh_bin="gh", git_bin="git", timeout_s=3600,
                 poll_interval_s=15, log=None):
        self.repo_root = Path(repo_root).resolve()
        self.remote = remote
        self.workflow = workflow
        self.branch_prefix = branch_prefix
        self.worktree_root = (Path(worktree_root) if worktree_root else
                              Path(os.environ.get("FIREHOSE_SCRATCH")
                                   or r"R:\firehose") / "wt")
        self.gh = gh_bin
        self.git = git_bin
        self.timeout_s = timeout_s
        self.poll_interval_s = poll_interval_s
        self.log = log or (lambda message: print(message, flush=True))

    # -- process helpers -------------------------------------------------

    def _run(self, args, cwd=None, check=True, timeout=None):
        proc = subprocess.run(
            args, cwd=str(cwd or self.repo_root), text=True,
            capture_output=True, timeout=timeout)
        if check and proc.returncode != 0:
            raise RuntimeError(
                f"{' '.join(map(str, args))} exited {proc.returncode}: "
                f"{(proc.stderr or proc.stdout).strip()[:1500]}")
        return proc

    def repo_slug(self) -> str:
        """``owner/name`` of the remote (ssh or https URL)."""
        url = self._run([self.git, "remote", "get-url", self.remote]).stdout.strip()
        match = re.search(r"github\.com[:/](?P<slug>[^/]+/[^/]+?)(?:\.git)?$", url)
        if not match:
            raise RuntimeError(f"cannot parse GitHub slug from remote {url!r}")
        return match.group("slug")

    # -- one round -------------------------------------------------------

    def run_round(self, candidates: dict[str, Path], round_no: int) -> RoundOutcome:
        """Stage, push and collect one batch round."""
        slug = self.repo_slug()
        branch = f"{self.branch_prefix}-{time.strftime('%Y%m%d-%H%M%S')}-r{round_no}"
        self.worktree_root.mkdir(parents=True, exist_ok=True)
        worktree = self.worktree_root / sanitize_id(branch)
        if worktree.exists():
            self._run([self.git, "worktree", "remove", "--force", str(worktree)],
                      check=False)
        self._run([self.git, "worktree", "add", "-B", branch, str(worktree), "HEAD"])
        try:
            batch_dir = worktree / "math-firehose" / "candidates" / "batch"
            if batch_dir.exists():
                import shutil
                shutil.rmtree(batch_dir)
            stage_batch(batch_dir, candidates)
            self._run([self.git, "add", "math-firehose/candidates/batch"],
                      cwd=worktree)
            self._run([self.git, "commit", "-m",
                       f"firehose(batch r{round_no}): {len(candidates)} candidate(s)"],
                      cwd=worktree)
            self._run([self.git, "push", "-u", self.remote, branch], cwd=worktree)
        finally:
            self._run([self.git, "worktree", "remove", "--force", str(worktree)],
                      check=False)

        run = self._wait_for_run(slug, branch)
        run_id = int(run["databaseId"])
        self.log(f"round {round_no}: watching run {run_id} ({run.get('url', '')})")
        self._run([self.gh, "run", "watch", str(run_id), "--repo", slug,
                   "--interval", str(self.poll_interval_s)], check=False,
                  timeout=self.timeout_s)
        view = json.loads(self._run(
            [self.gh, "run", "view", str(run_id), "--repo", slug,
             "--json", "databaseId,conclusion,status,url"]).stdout or "{}")
        download_dir = Path(tempfile.mkdtemp(prefix=f"ci-round-{round_no}-",
                                            dir=str(self.worktree_root)))
        self._run([self.gh, "run", "download", str(run_id), "--repo", slug,
                   "--dir", str(download_dir)], check=False)
        artifacts = parse_artifact_dir(download_dir)
        outcome = RoundOutcome(round_no=round_no, run_id=run_id,
                               run_url=view.get("url") or run.get("url") or "")
        for candidate_id in candidates:
            safe = sanitize_id(candidate_id)
            entry = artifacts.get(safe) or {}
            result = entry.get("result") or {}
            if result.get("status") == "pass":
                outcome.passed.append(candidate_id)
            elif entry:
                outcome.failed.append(candidate_id)
                outcome.diagnostics[candidate_id] = entry.get("diagnostics") or []
            else:
                outcome.failed.append(candidate_id)
                outcome.diagnostics[candidate_id] = [{
                    "error_type": "missing_artifact",
                    "message": f"no artifact for shard {safe} "
                               f"(run conclusion {view.get('conclusion')!r})",
                    "goal_state": "",
                }]
        return outcome

    def _wait_for_run(self, slug: str, branch: str) -> dict:
        deadline = time.monotonic() + 300
        while time.monotonic() < deadline:
            proc = self._run(
                [self.gh, "run", "list", "--repo", slug,
                 "--workflow", self.workflow, "--branch", branch,
                 "--limit", "1", "--json",
                 "databaseId,status,conclusion,url,headSha"], check=False)
            try:
                runs = json.loads(proc.stdout or "[]")
            except json.JSONDecodeError:
                runs = []
            if runs:
                return runs[0]
            time.sleep(self.poll_interval_s)
        raise RuntimeError(f"no workflow run appeared for branch {branch}")


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Push a batch of Lean candidates, collect compiler "
                    "diagnostics and iterate up to N rounds.")
    parser.add_argument("--repo-root", default=".")
    parser.add_argument("--candidates", required=True,
                        help="directory of <id>.lean (+ optional .meta.json)")
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--max-candidates", type=int, default=MAX_CANDIDATES)
    parser.add_argument("--fixer-cmd", default=None,
                        help="command: <fixer> <id> <candidate> <diagnostics> "
                             "-> new source on stdout")
    parser.add_argument("--branch-prefix", default="firehose/batch")
    parser.add_argument("--worktree-root", default=None)
    parser.add_argument("--timeout", type=int, default=3600)
    parser.add_argument("--dry-run", action="store_true",
                        help="only stage and list the batch, no push")
    parser.add_argument("--report", default=None,
                        help="write the LoopResult JSON here")
    args = parser.parse_args(argv)

    source_dir = Path(args.candidates)
    files = sorted(source_dir.glob("*.lean"))
    if not files:
        print(f"ci_loop: no .lean files under {source_dir}", file=sys.stderr)
        return 2
    candidates = {path.stem: path for path in files[: args.max_candidates]}
    if args.dry_run:
        for candidate_id, path in candidates.items():
            print(f"{sanitize_id(candidate_id)}\t{path}")
        return 0
    if not args.fixer_cmd:
        print("ci_loop: --fixer-cmd is required unless --dry-run",
              file=sys.stderr)
        return 2

    backend = CiBackend(repo_root=args.repo_root,
                        branch_prefix=args.branch_prefix,
                        worktree_root=args.worktree_root,
                        timeout_s=args.timeout)

    def verify_round(pending, round_no):
        paths = {cid: candidates[cid] for cid in pending}
        return backend.run_round(paths, round_no)

    fixer = args.fixer_cmd.split()

    def fix(candidate_id, diagnostics, round_no):
        candidate_path = candidates[candidate_id]
        with tempfile.NamedTemporaryFile(
                "w", suffix=".json", delete=False, encoding="utf-8") as handle:
            json.dump(diagnostics, handle, indent=2)
            diagnostics_path = handle.name
        try:
            proc = subprocess.run(
                [*fixer, candidate_id, str(candidate_path), diagnostics_path],
                capture_output=True, text=True, timeout=1800)
        finally:
            try:
                os.unlink(diagnostics_path)
            except OSError:
                pass
        if proc.returncode != 0 or not proc.stdout.strip():
            return None
        candidate_path.write_text(proc.stdout, encoding="utf-8")
        return proc.stdout

    sources = {cid: path.read_text(encoding="utf-8")
               for cid, path in candidates.items()}
    result = run_loop(sources, verify_round, fix, rounds=args.rounds,
                      log=print)
    report = json.dumps(result.to_dict(), indent=2)
    if args.report:
        Path(args.report).write_text(report + "\n", encoding="utf-8")
    print(report)
    return 0 if result.winners else 1


if __name__ == "__main__":
    raise SystemExit(main())
