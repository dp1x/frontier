# Phase 16 direct-harvest report (in-session, 2026-12-21)

=== PHASE 16 DIRECT-HARVEST REPORT ===

## 1. What happened at 04:40 to now, and the status of #327658 / #327660

The background automation `aut_295cc11a20013aynHPk9RJzntX` ("firehose overnight
wave", every 40 min) kept running until its 12:20 local expiry: 13 runs total.
Per `PROGRESS.md` it executed waves 3-13 between 04:40 and 12:12 - every wave
locked 8 live-clean targets, found all of them research-level, wrote 0
candidates and opened 0 PRs - then did the final wrap-up at 12:12. It is now
`done` (expired); no stale wave lock existed (`R:\firehose\WAVE.lock` absent),
so this session took over execution cleanly with no timer to disarm.

- #327658 `PartitionParity.subbarao.odd.R2.H1.R1`: **OPEN, not merged**, no
  comments or reviews, last updated 2026-12-20T13:08Z.
- #327660 `PerfectNumbers.odd_perfect_number.lower_bound.R2.H2.R1`: **OPEN,
  not merged**, same state. Since it did not merge, the Euler-theorem leaf
  `R2.H2.R1.H1` was not promoted into Wave 1.

## 2. Wave-by-wave table

| Wave | elapsed | fresh commits scanned | clean locked | CI green (proof/disproof/reduction) | sniped | auto-PRs | CI run URLs |
|---|---|---|---|---|---|---|---|
| 1 | ~40 min | 100 commits / 2h: 13 statements + 29 reductions; 0/18 pool statements clean | 2 reductions (salvaged CI-verified, never submitted) | 2 reductions | 0 | 2 | https://github.com/dp1x/frontier/actions/runs/50800670178 |
| 2 | ~60 min | pool sweep 24 checked: 2 clean (both research-level) | 1 reduction written (Green14.W_3_19.R3.H2.R1) | 0 | 0 | 0 | https://github.com/dp1x/frontier/actions/runs/50803727336 (cancelled after 47 min on a 502 KB parent) |
| 3 | ~45 min | 1h feed: 34 statements + 42 reductions; 30 live-checked: 1 clean (mo-280940, research-level) | 2 reductions (Lovasz dense H1, wp-ryser R2.H2) | 2 reductions | 0 | 1 | https://github.com/dp1x/frontier/actions/runs/50805337943 (parse error) then https://github.com/dp1x/frontier/actions/runs/50806255521 (both pass) |

## 3. All auto-PRs opened

| PR # | target ID | kind | upstream CI | merged? | URL |
|---|---|---|---|---|---|
| 331726 | CarmichaelTotient.carchimaelTotient_bound.R1.H1.R1 | reduction | pass (2m04s) | no - open | https://github.com/lefttosolve2/open-math-agents/pull/331726 |
| 331729 | Green14.W_3_20.R2.H2.R1 | reduction | pass (2m32s) | no - open | https://github.com/lefttosolve2/open-math-agents/pull/331729 |
| 331869 | LovaszConjecture.lovasz_conjecture.variants.dense.R1.H1.R1 | reduction | pending at close | no - open | https://github.com/lefttosolve2/open-math-agents/pull/331869 |

Not opened: `wp-ryser-s-conjecture.R2.H2.R1` - CI-green here but gate 1
correctly blocked it because upstream merged the identical reduction while our
CI round ran; archived to `candidates/superseded_upstream/`.

## 4. System health and PID audit

- Free RAM: 5.88 GB at start, 2.17 GB at close (minimum observed). No wave was
  aborted for health: the 3-consecutive-checks-below-2.0 GB condition never
  triggered.
- `R:` peak: 4096 MB used / 0 free during a failed blobless upstream clone
  checkout; cleaned in the same session. At close: 198 MB used, 3.81 GB free;
  `R:\firehose` = 71.3 MiB (cap 512 MiB).
- PIDs: no firehose child processes were spawned by the driver; only harness
  background shells (CI rounds, clone). **0 broad kills.** Ledger: 2 historical
  test entries, 0 running.
- Final commit on `feat/math-firehose`: `df1095055e9a9286d61d71b132ec3c37576a3a49`.

## 5. Honest yield and next lever

- **Contestation on 0-2h fresh commits: 29 of 30 = 97%** (Phase 15 baseline
  ~85-86%). Pool sweep: 22 of 24 = 92%. The swarm now claims brand-new
  statements within about an hour.
- **Highest-yielding lane: reductions** - 3 PRs from 4 CI rounds, 2 upstream CI
  passes at close, and one target merged upstream mid-round. Proofs: 0
  (every elementary statement checked already had 3-5 open proof PRs).
  Disproofs: 0 - the false-as-formalized statements found (mo-356494,
  mo-462625 unconstrained Prop fields, mo-401135 flawed witness) are all
  already contested by open proof PRs, so gate 1 rejects a disproof PR too.
- **No newly verified mathematical finding this session.** The PRs are
  reductions, which upstream merges but which only pay when the tree closes.
- **Next lever:** keep mining reductions on near-root `H` nodes (published
  theorem splits), not fresh statements. The pre-verified reduction stock is
  now exhausted. `Green14.W_3_19.R3.H2.R1` sits in `candidates/slow-batch`
  awaiting a dedicated round with a guaranteed warm olean for its 502 KB parent.
  The auto-PR cap has 22 slots unused.
