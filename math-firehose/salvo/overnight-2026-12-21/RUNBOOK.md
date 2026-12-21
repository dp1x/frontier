# Overnight runbook - Phase 15 closed-loop harvest

Binding brief for every unattended wave on 2026-12-21. Read this file first,
then `PROGRESS.md`, `OPENED-PRS.md`, `AUTOPR-HALT` (its presence pauses all
auto-PRs), and `C:\Users\Dhane\frontier\math-firehose\ledgers\overnight-tried.jsonl`.

## Mission

Sustained, RAM-cautious, crash-proof harvest of CI-green Lean proof/disproof
submissions for live-clean targets of `lefttosolve2/open-math-agents`
(branch `feat/math-firehose` of `dp1x/frontier`). Target 8-10 h wall clock,
graceful stop at 9h45m. No local Lean: verification is GitHub Actions only.

## Hard rules (never break)

1. **No local heavy compute**: no `lean`, `lake`, `cargo build`, `gcc`, SAT
   sweeps, multiprocessing pools, giant JSON loads. Single-threaded Python
   scripts < 150 MiB RSS only.
2. **PID hygiene**: every background process you spawn goes into
   `R:\firehose\pids.json` with its exact PID and start time
   (`python math-firehose/overnight.py pids add --pid P --cmd HINT --wave W`).
   At wave end run `pids reap --wave W`. NEVER kill by image name; the reaper
   verifies PID + start time + command-line hint and refuses on PID reuse.
3. **R: discipline**: `R:\firehose\` stays <= 512 MiB. Wave scratch lives in
   `R:\firehose\wave-W\` and is deleted at wave end. Winners, receipts and
   ledgers are persisted on C: (salvo dir / candidates / ledgers).
4. **Never touch `main`** of `dp1x/frontier`. Commits only on
   `feat/math-firehose`, signed, identity `Dhanesh <dhaneshpanjnani@gmail.com>`
   (already configured). No `Co-authored-by:` trailers.
5. **GitHub limits**: search 30/min (use the cached triage limiter); on
   403/429 back off 60s -> 120s -> 300s -> 600s. Never push `firehose/ci-runner`
   while a run on it is still executing (poll `gh run list --branch
   firehose/ci-runner --limit 1 --json status` every 30 s).
6. **Auto-PR only through the gate**: `overnight.py gate --open-pr` after ALL
   of: final live dedup clean (0 conflicting open PRs on target and every R/H
   ancestor, not in /api/solved, **and proofs/<id>.lean absent from upstream
   main** - the API solved flag lags merges, so the file index in
   `overnight.py already_on_main` is the ground truth), lint 0 violations, literal target pin
   (`type_of% @OMA.S_<id>.main`, no `@H1` loophole), CI green with
   `OMA guard: ok` and axioms ⊆ {propext, Classical.choice, Quot.sound},
   byte-identical packaging. Max 25 PRs, >= 20 s apart. If upstream rejects a
   PR unexpectedly, create `AUTOPR-HALT` and stop auto-PRing.
   **Tonight reductions are staged only, never auto-PR'd** (weak-reduction risk).
7. No claim of success without CI evidence. Preserve negative results.

## One wave (run from `C:\Users\Dhane\frontier`)

```powershell
# 0. one wave at a time
python math-firehose\overnight.py wave-lock --wave W   # exit if not acquired
python math-firehose\overnight.py health                # pause if action == pause
python math-firehose\overnight.py pids reap --wave (W-1)
# delete the previous wave scratch after persisting its results
Remove-Item -Recurse -Force R:\firehose\wave-(W-1) -ErrorAction SilentlyContinue

# 1. lock live-clean targets (never skip the live check)
python math-firehose\overnight.py lock --n 6 --wave W
#    -> R:\firehose\wave-W\locked.json ; statements vendored under
#       math-firehose\lean\oma\statements\

# 2. write candidates (one per target) into math-firehose\candidates\batch\
#    <id>.lean + <id>.lean.meta.json, exact format:
#    import OMAStatements.S_<sanitized id>
#    namespace OMA
#    theorem solution : type_of% @OMA.S_<sanitized id>.main := by ...
#    end OMA
#    (disproof: theorem disproof : ¬ (type_of% @...) := by ...)
#    Triage: skip research-level monsters early (deep geometry/analysis,
#    exhaustive searches, open conjectures). Read the statement first.

# 3. lint everything before CI
python math-firehose\lint.py math-firehose\candidates\batch\*.lean

# 4. one CI round (waits for the run, downloads shard artifacts)
python math-firehose\ci_runner.py --batch-dir math-firehose\candidates\batch `
  --round W --watch --out math-firehose\salvo\overnight-2026-12-21\ci-round-W.json

# 5. winners: all five gates, then (and only then) the PR
python math-firehose\overnight.py gate --candidate math-firehose\candidates\batch\<id>.lean `
  --ci-outcome math-firehose\salvo\overnight-2026-12-21\ci-round-W.json --open-pr
#    losers: record in ledgers/overnight-tried.jsonl (outcome + first error)
#    NOTE: the shard id `<id>-1` in the CI outcome is the verifier's log file,
#    not a second candidate - only `<id>.result.json` decides pass/fail.

# 6. checkpoint and release (move candidates out of the batch dir first:
#    green -> candidates\verified\, red -> candidates\attempts\wave-W\)
python math-firehose\overnight.py checkpoint --wave W --message "firehose: overnight wave W" `
  --row "| W | ... |" --paths math-firehose\salvo\overnight-2026-12-21
python math-firehose\overnight.py wave-unlock
```

## Stop conditions

- Elapsed >= 9h45m from 2026-12-21T02:46+04:00 (i.e. >= 12:31 local): run the
  final wrap-up (status of every PR in OPENED-PRS.md, reap all PIDs, delete R:
  scratch, push, write the morning briefing) and stop.
- `AUTOPR-HALT` present: keep harvesting/staging, no PRs.
- 25 PRs reached: staging only.
- Free RAM < 2.0 GB on 3 consecutive checks: abort gracefully with a report.
- Rate-limited twice in a row beyond 10 min: end the wave, checkpoint.
