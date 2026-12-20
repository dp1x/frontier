"""Push one batch of Lean candidates onto a single reusable CI branch.

Phase 11 pushed every round to a brand-new ``firehose/batch-*`` branch.  GitHub
Actions caches are scoped per branch, so each new branch missed the warm
``-v3`` cache and re-ran the whole ``prepare-cache`` job (≈5 min of Lean
dependency work).  This driver keeps ONE branch (default
``firehose/ci-runner``): each round is a new commit on top of it, so every run
after the first restores the warm elan + ``.lake`` cache in seconds.

Usage:
    python math-firehose/ci_runner.py --batch-dir DIR --round 1 --watch
    python math-firehose/ci_runner.py --batch-dir DIR --round 2 --watch \
        --out math-firehose/candidates/salvo/round-2-outcome.json

The worktree lives on the scratch disk; the pushed branch is the only durable
state.  ``--dry-run`` stages the batch without committing or pushing.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

DEFAULT_BRANCH = "firehose/ci-runner"
MAX_CANDIDATES = 20
# Harness files kept identical to the development branch on the runner branch,
# so a CI round exercises the current checker, not the one the branch was cut
# from.
HARNESS_FILES = (
    ".github/workflows/math-firehose.yml",
    "math-firehose/lean/check_axioms.py",
    "math-firehose/lean/verify_candidate.py",
    "math-firehose/lint.py",
    "math-firehose/stage_oma.py",
    "math-firehose/ci_candidates.py",
)


def _run(args, cwd=None, check=True, timeout=None):
    proc = subprocess.run([str(a) for a in args], cwd=str(cwd) if cwd else None,
                          text=True, capture_output=True, timeout=timeout)
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"{' '.join(map(str, args))} exited {proc.returncode}: "
            f"{(proc.stderr or proc.stdout).strip()[:1500]}")
    return proc


def _git(repo, *args, check=True):
    return _run(["git", *args], cwd=repo, check=check)


def ensure_worktree(repo, worktree, branch, log=print):
    """Check out ``branch`` in ``worktree`` (fast-forwarding to origin)."""
    worktree = Path(worktree)
    if worktree.exists():
        _git(worktree, "fetch", "origin", branch, check=False)
        _git(worktree, "reset", "--hard", f"origin/{branch}", check=False)
        _git(worktree, "clean", "-fd", "math-firehose/candidates/batch",
             check=False)
        return worktree
    worktree.parent.mkdir(parents=True, exist_ok=True)
    remote = _git(repo, "ls-remote", "--heads", "origin", branch, check=False)
    base = f"origin/{branch}" if remote.stdout.strip() else "HEAD"
    _git(repo, "worktree", "add", "-B", branch, str(worktree), base)
    log(f"worktree {worktree} on {branch} (base {base})")
    return worktree


def stage_batch(worktree, files, oma_source=None, harness_root=None,
                log=print):
    """Replace ``candidates/batch`` with ``files`` (max 20, .lean + sidecars).

    ``oma_source``: optional ``math-firehose/lean/oma`` directory whose
    ``statements/`` and ``reductions/`` files are copied into the worktree so
    the batch's imports exist on the branch.  ``harness_root``: optional repo
    root whose ``HARNESS_FILES`` are copied over the branch's older copies.
    """
    worktree = Path(worktree)
    files = [Path(f) for f in files]
    if not files:
        raise ValueError("no candidate files")
    if len(files) > MAX_CANDIDATES:
        raise ValueError(f"{len(files)} candidates exceed the "
                         f"{MAX_CANDIDATES}-runner cap")
    if harness_root is not None:
        harness_root = Path(harness_root)
        for rel in HARNESS_FILES:
            source = harness_root / rel
            if source.is_file():
                dest = worktree / rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(source, dest)
    if oma_source is not None:
        oma_source = Path(oma_source)
        for sub in ("statements", "reductions"):
            source_dir = oma_source / sub
            if not source_dir.is_dir():
                continue
            target_dir = worktree / "math-firehose" / "lean" / "oma" / sub
            target_dir.mkdir(parents=True, exist_ok=True)
            for path in source_dir.glob("*.lean"):
                shutil.copy2(path, target_dir / path.name)
    batch = worktree / "math-firehose" / "candidates" / "batch"
    if batch.exists():
        shutil.rmtree(batch)
    batch.mkdir(parents=True)
    staged = []
    for source in files:
        dest = batch / source.name
        shutil.copy2(source, dest)
        staged.append(dest)
        sidecar = source.with_name(source.name + ".meta.json")
        if sidecar.is_file():
            shutil.copy2(sidecar, batch / (source.name + ".meta.json"))
    log(f"staged {len(staged)} candidate(s) in {batch}")
    return staged


def push_round(worktree, branch, round_no, log=print):
    worktree = Path(worktree)
    _git(worktree, "add", "-A", "math-firehose/candidates/batch",
         "math-firehose/lean/oma", ".github/workflows/math-firehose.yml",
         "math-firehose/lean/check_axioms.py",
         "math-firehose/lean/verify_candidate.py",
         "math-firehose/lint.py", "math-firehose/stage_oma.py",
         "math-firehose/ci_candidates.py")
    status = _git(worktree, "status", "--porcelain")
    if not status.stdout.strip():
        raise RuntimeError("nothing staged; refusing an empty round")
    _git(worktree, "commit", "-m",
         f"firehose(ci-runner r{round_no}): staged batch")
    _git(worktree, "push", "origin", f"HEAD:{branch}")
    sha = _git(worktree, "rev-parse", "HEAD").stdout.strip()
    log(f"pushed {sha[:12]} to {branch}")
    return sha


def wait_for_run(slug, branch, sha, deadline_s=300, poll_s=10, log=print):
    deadline = time.monotonic() + deadline_s
    while time.monotonic() < deadline:
        proc = _run(["gh", "run", "list", "--repo", slug, "--branch", branch,
                     "--limit", "10", "--json",
                     "databaseId,headSha,status,conclusion,url"], check=False)
        try:
            runs = json.loads(proc.stdout or "[]")
        except json.JSONDecodeError:
            runs = []
        for run in runs:
            if run.get("headSha") == sha:
                return run
        time.sleep(poll_s)
    raise RuntimeError(f"no workflow run appeared for {branch}@{sha[:12]}")


def collect_run(slug, run_id, artifact_dir, log=print):
    artifact_dir = Path(artifact_dir)
    if artifact_dir.exists():
        shutil.rmtree(artifact_dir)
    artifact_dir.mkdir(parents=True)
    _run(["gh", "run", "download", str(run_id), "--repo", slug,
          "--dir", str(artifact_dir)], check=True)
    outcome = {}
    for path in artifact_dir.rglob("*.result.json"):
        cid = path.name[: -len(".result.json")]
        result = json.loads(path.read_text(encoding="utf-8"))
        entry = outcome.setdefault(cid, {})
        entry["result"] = result
    for path in artifact_dir.rglob("*.diagnostics.json"):
        cid = path.name[: -len(".diagnostics.json")]
        try:
            diagnostics = json.loads(path.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            diagnostics = []
        outcome.setdefault(cid, {})["diagnostics"] = diagnostics
    for path in artifact_dir.rglob("*.log"):
        cid = path.name[: -len(".log")]
        outcome.setdefault(cid, {})["log_tail"] = path.read_text(
            encoding="utf-8", errors="replace")[-4000:]
    log(f"downloaded {len(outcome)} shard artifact(s) from run {run_id}")
    return outcome


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--repo-root", default=str(Path(__file__).resolve().parent.parent))
    parser.add_argument("--branch", default=DEFAULT_BRANCH)
    parser.add_argument("--worktree", default=None)
    parser.add_argument("--batch-dir", required=True,
                        help="directory of <id>.lean (+ .meta.json) files")
    parser.add_argument("--oma-dir", default=None,
                        help="math-firehose/lean/oma directory whose vendored "
                             "statements/reductions are committed with the "
                             "batch (default: <repo>/math-firehose/lean/oma)")
    parser.add_argument("--round", type=int, required=True)
    parser.add_argument("--out", default=None,
                        help="write the round outcome JSON here")
    parser.add_argument("--watch", action="store_true",
                        help="wait for the run and download its artifacts")
    parser.add_argument("--timeout", type=int, default=3600)
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args(argv)

    repo = Path(args.repo_root)
    worktree = Path(args.worktree or (
        Path(os.environ.get("FIREHOSE_SCRATCH") or r"R:\firehose")
        / "wt" / "ci-runner"))
    files = sorted(Path(args.batch_dir).glob("*.lean"))
    if not files:
        print(f"ci_runner: no .lean files under {args.batch_dir}",
              file=sys.stderr)
        return 2
    ensure_worktree(repo, worktree, args.branch)
    oma_source = Path(args.oma_dir) if args.oma_dir else (
        repo / "math-firehose" / "lean" / "oma")
    stage_batch(worktree, files, oma_source=oma_source, harness_root=repo)
    if args.dry_run:
        return 0
    sha = push_round(worktree, args.branch, args.round)
    if not args.watch:
        print(sha)
        return 0

    slug = "dp1x/frontier"
    run = wait_for_run(slug, args.branch, sha)
    run_id = run["databaseId"]
    print(f"watching run {run_id} ({run.get('url')})")
    _run(["gh", "run", "watch", str(run_id), "--repo", slug,
          "--interval", "15"], check=False, timeout=args.timeout)
    view = json.loads(_run(
        ["gh", "run", "view", str(run_id), "--repo", slug, "--json",
         "databaseId,status,conclusion,url"]).stdout or "{}")
    artifact_dir = Path(tempfile.mkdtemp(
        prefix=f"ci-runner-r{args.round}-", dir=str(worktree.parent)))
    shards = collect_run(slug, run_id, artifact_dir)
    outcome = {
        "round": args.round,
        "branch": args.branch,
        "head_sha": sha,
        "run_id": run_id,
        "run_url": view.get("url") or run.get("url") or "",
        "conclusion": view.get("conclusion"),
        "passed": sorted(cid for cid, entry in shards.items()
                         if (entry.get("result") or {}).get("status") == "pass"),
        "failed": sorted(cid for cid, entry in shards.items()
                         if (entry.get("result") or {}).get("status") != "pass"),
        "shards": shards,
    }
    if args.out:
        out = Path(args.out)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(outcome, indent=2, ensure_ascii=False) + "\n",
                       encoding="utf-8")
        print(f"wrote {out}")
    print(json.dumps({"round": args.round, "run_url": outcome["run_url"],
                      "passed": outcome["passed"],
                      "failed": outcome["failed"]}, indent=1))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
