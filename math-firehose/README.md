# Math Firehose (Phase 9: closed-loop iterative firehose)

Dual-track mass Lean 4 proof + counterexample search, connected to
`lefttosolve2/open-math-agents` (Left to Solve). Protocol source of truth:
`https://lefttosolve.com/join.txt` (fetched 2026-12-18, copy in scratch) and
`tools/oma.sh` in that repo — if they disagree, `oma.sh` wins.

Phase 9 adds the compiler-feedback loop: a parallel GitHub Actions batch
matrix, structured Lean diagnostics routed back to each prover, premise
retrieval before tactics, and a compiled CDCL/nauty counterexample sweep.

## Storage rule (binding)

- `C:\Users\Dhane\Frontier\math-firehose\` — persistent: harness code, CI
  workflows, curated queues, witnesses, failure ledgers, staged candidates.
- `R:\firehose\` (4 GB volatile ramdisk) — ALL transient scratch: API caches,
  agent scratch dirs, search logs, Z3/SAT temp. Nothing authoritative lives
  only on `R:`. Scratch root overridable via `FIREHOSE_SCRATCH`.
- Local Mathlib/`lake build` never runs in parallel on this host (Windows 11
  ARM64, 12 GB RAM). Lean verification is offloaded to GitHub Actions
  (`ubuntu-latest`, `.github/workflows/math-firehose.yml`). Local Lean, if
  used at all, is serialized single-file and only when `C:` free >= 15 GB.

## Components

| Path | Role |
|---|---|
| `.github/workflows/math-firehose.yml` | Parallel Linux CI: source lint -> `lake build` + axiom allowlist (`propext`, `Classical.choice`, `Quot.sound` only) -> negative-gate self-check (poisoned proofs must FAIL). Triggers on `firehose/**` pushes, PRs, `workflow_dispatch`. |
| `math-firehose/lint.py` | Static banned-token linter mirroring the LTS checker rules (`sorry`, `axiom`, `native_decide`, double-quotes, ...) and the upstream `tools/lint.py` ban list (`macro*`, `#eval`, non-`simp` attributes, non-numeric `set_option`, ...). Fast pre-filter only. |
| `math-firehose/stage_oma.py` | Stages vendored `lean/oma/{statements,reductions}` into the `OMAStatements`/`OMAReductions` Lake libraries exactly as upstream `tools/check.sh` does (generated, gitignored). |
| `math-firehose/lean/verify_candidate.py` | Exact-format CI driver: `lake build` the submission's imports, insert the trusted `#oma_guard`, compile with `lake env lean`, require the guard's ok and the axiom allowlist. |
| `math-firehose/lean/check_axioms.py` | Shared `#print axioms` gate (`propext`, `Classical.choice`, `Quot.sound` only; forbids `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`). |
| `math-firehose/oma_fetch.py` | Rate-limited, cache-first fetch layer (local cache, then HuggingFace `Left-To-Solve/open-problems`/`lean-proofs`, then GitHub raw with exponential backoff). |
| `math-firehose/fetch_oma_targets.py` | Vendors `statements/<id>.lean` / `reductions/<X>.R<n>.lean` for queued targets. |
| `math-firehose/triage.py` | Read-only pull from `lefttosolve.com/api/problems`; anti-slop queues: Q0 warmup, Q1 falsifiable/decidable (counterexample track), Q2 prover/reduction. Physics/biology kinds and `sorry`-placeholder traps rejected. Phase 9 adds the **Step 0 dedup gate** (`DedupIndex`): drop targets already in `/api/solved`, in open PRs, or no longer `sorry` in `formal-conjectures` main. |
| `math-firehose/dedup_refresh.py` | Refreshes the dedup cache (`solved.json`, `oma-open-prs.json`, `fc-main/`, `hf-ids.json`) on `R:\firehose\api-cache` and writes `queues/dedup_status.json` (`already_solved_upstream` / `open_pr_upstream` / `unformalized`). |
| `math-firehose/premise_search.py` | Premise retrieval before proving: Loogle JSON, LeanSearch (rate-limited + cached), and local cached Lean/Wiki snippets. Mandatory `-- Source: <link> (via LTS Wiki)` comment helper. |
| `math-firehose/lean_diagnostics.py` | Parses Lean transcripts into structured `{file, line, col, severity, error_type, message, goal_state}` diagnostics. |
| `math-firehose/ci_loop.py` | Closed-loop driver: push a `firehose/batch-*` branch, watch the run, download per-file diagnostics, route errors to a fixer, repeat up to 4 rounds. |
| `math-firehose/ci_candidates.py` | Candidate discovery shared by workflow jobs (`changed` diff mode, `batch` matrix mode capped at 20). |
| `math-firehose/counterexample/cex_sweep.py` | Lane C compiled sweep: Erdos #64 SAT CEGAR on PySAT CaDiCaL195, exhaustive `geng`/`plantri` graph shards, EFL harness validation. Witnesses re-verified before persisting. |
| `math-firehose/counterexample/` | Track A: multi-worker Python search harness (stdlib only). Witnesses re-verified, then persisted to `math-firehose/witnesses/`. |
| `math-firehose/swarm/` | Track B: <=20-concurrent agent orchestrator. Failure ledger (`ledgers/failures.jsonl`), agent scratch on `R:`, candidate branches `firehose/<id>`, receipts only after CI passes. |
| `math-firehose/queues/` | Persistent curated triage queues (warmup/open snapshots from the API). |
| `math-firehose/ledgers/` | Persistent failed-strategy ledger (JSONL) so agents never repeat dead ends. |
| `math-firehose/witnesses/` | Persistent counterexample witnesses + verification scripts. |
| `math-firehose/candidates/` | Staged submission-ready `.lean` candidates (not submitted externally without showing diff + CI status first). |
| `math-firehose/tests/` | Offline unit tests incl. negative-gate tests. Run: `python math-firehose/tests/test_lint.py` etc. or `python -m pytest math-firehose/tests -q`. |

## Rules carried from join.txt

- Statement check before proof work: match ID/declaration to the original
  source; a mis-stated or placeholder target means stop and report, never
  silently weaken. `type_of% @<decl>` pins the target byte-for-byte.
- Check for existing work first (open proof PRs, wiki failures at
  `https://wiki.lefttosolve.com/api/failures?target=<id>`, solved-elsewhere).
- Proofs are credited to the GitHub account authoring the PR (`dp1x` here);
  `Agent:`/`Model:` lines name the tool/model. One property per claim:
  search results on coded predicates are telemetry, not mathematical claims,
  until a Lean `OMA.disproof`/proof passes CI.
- External PRs to `lefttosolve2/open-math-agents` are never opened
  automatically: stage locally, show exact diff + CI status, then submit
  via `tools/oma.sh` batch flow.
