# PHASE 13 REPORT (working draft)

Branch `feat/math-firehose`, 2026-12-20.

## 1. LIVE PRs OPENED (#1 & #4)

| # | candidate | upstream PR | file | branch | commit | CI |
|---|---|---|---|---|---|---|
| 1 | `PartitionParity.subbarao.odd.R2.H1.R1` | https://github.com/lefttosolve2/open-math-agents/pull/327658 | `reductions/PartitionParity.subbarao.odd.R2.H1.R1.lean` | `dp1x:firehose/partition-subbarao-h1-r1` | `67c6cdddb6e4` | pass 1m57s |
| 4 | `PerfectNumbers.odd_perfect_number.lower_bound.R2.H2.R1` | https://github.com/lefttosolve2/open-math-agents/pull/327660 | `reductions/PerfectNumbers.odd_perfect_number.lower_bound.R2.H2.R1.lean` | `dp1x:firehose/perfect-h2-r1` | `c5ad1bce16a8` | pass 2m2s |

CI check URLs:
- #327658: https://github.com/lefttosolve2/open-math-agents/actions/runs/50629235388/job/156224033406
- #327660: https://github.com/lefttosolve2/open-math-agents/actions/runs/50629656842/job/156225327768

Pre-flight (fresh `--live-refresh` at 2026-12-20, `livecheck-preflight.json`):
both targets `clean`; 0 existing reductions; no conflicting proof or reduction
PRs; parent reduction PRs not open (already merged).

`H1` loophole check: neither file contains `type_of%`; both `main` theorems
conclude the literal target `OMA.R_..._R2.H1` / `OMA.R_..._R2.H2`. `H1..Hk` are
local hypotheses of the reduction, do not mention the target, `main` or each
other, and `main` is pure logic. `math-firehose/lint.py`: 0 violations.

#2 (`CarmichaelTotient`) and #3 (`Green14.W_3_20`) were NOT submitted.

## 2. `Erdos207.R1.H2` AUDIT

Upstream PR **#238704** (author `s-m-a-r-t-ism`, filed 2026-12-09, OPEN) adds
exactly `proofs/Erdos207.erdos_207.R1.H2.lean` (+184, one file) containing
`theorem OMA.disproof : ¬ (OMA.R_Erdos207_erdos_207_R1.H2)`.

Verdict: it is a **disproof** of the step, not a proof of a false statement and
not a replacement reduction. Its argument is the same combinatorial core as our
Fano-plane counterexample: the projective Steiner triple system contains a
Pasch configuration (4 blocks on 6 points), contradicting the spreading claim
with `g = 4`. Our `fano_check.py` independently confirms 4 lines span 6 < 7
points. The PR body also notes the checker does not accept step disproofs yet
("not enabled yet"). No comment or issue was posted (no sign-off).

## 3. RUST 300x `R_3(C_10)` / `R_3(C_9)` CI CEGAR

Run https://github.com/dp1x/frontier/actions/runs/50632581010 (`cex-sweep.yml`,
ubuntu-latest, 900 s/shard, `FIREHOSE_NODE_BUDGET=100000000`), head
`c347dd8`.

| shard | status | elapsed | rounds | blocked cycles | rounds/s |
|---|---|---|---|---|---|
| `R_3(C_10)` K_19 | unknown (time limit) | 901.16 s | 8,758 | 5,146,826 | 9.72 |
| `R_3(C_10)` K_20 | unknown (scan budget) | 321.34 s | 6,177 | 3,625,770 | 19.22 |
| `R_3(C_10)` K_21 | unknown (scan budget) | 1.94 s | 37 | 13,400 | - |
| `R_3(C_9)` K_32 rainbow (SAT-only) | unknown (scan budget) | 1.24 s | 59 | 22,400 | - |
| `R_3(C_9)` K_33 rainbow (SAT-only) | unknown (scan budget) | 1.16 s | 62 | 23,600 | - |

No SAT/UNSAT result and no witness was persisted. Phase 11 comparison: the
only repo record (`witnesses/phase12/ramsey-c10/benchmark.json`) attributes
235 s to the standalone K_20 cycle scan; the brief's "3,455 rounds / 235 s"
(14.7 rounds/s) could not be corroborated. Rust K_20 reaches 19.2 rounds/s at
the CEGAR level (SAT solving now dominates), after a 300x faster cycle scan.
Artifacts: `math-firehose/witnesses/phase13/ramsey-bench/`.

## 4. OEIS RECURRENCE / MODULAR PROVER SALVO (0/2 CI-GREEN)

Mining funnel (live `/api/problems?source=OEIS`, 2026-12-20):

| stage | count |
|---|---|
| OEIS-sourced problems | 461 |
| `kind=open`, not solved | 353 |
| no solution and no existing reduction steps | 15 |
| rejected: `.answer` placeholders | 12 |
| genuine conjectures | 3 |
| live Step-0 clean (0 conflicting PRs) | 2 |

The 15 no-existing-work roots (rank order): `OeisA71524.conjecture2`,
`OeisA110475.conjecture` (premature: open reduction PR #6370),
`OeisA119563.conjecture`, then 12 `.answer` placeholders:
`OeisA113257.conjecture2`, `OeisA86766.conjecture1`, `OeisA70518.conjecture`,
`OeisA102847.conjecture`, `OeisA116150.conjecture`, `OeisA107247.conjecture`,
`OeisA113271.conjecture1`, `OeisA113257.conjecture1`, `OeisA113213.conjecture`,
`OeisA71532.conjecture3_value`, `OeisA53067.conjecture`, `OeisA86766.conjecture3`.

The 12 placeholders define `conjecture.answer = ...`; per the brief they are
rejected, not proved. The 3 genuine ones are open research conjectures
(determinant nonvanishing, infinitely many primes of a Fermat/Mersenne-type
sequence, and a representation iff), so the 16-agent salvo was scaled to the
2 live-clean targets by evidence, not filled to 16.

| round | dispatched | complete `OMA.solution` | CI-green |
|---|---|---|---|
| R1 (subagent pass) | 2 | 0 | 0 |
| R2-R4 | not run - nothing to repair into a submission |

Both agents produced lint-clean partial attempts, preserved in
`math-firehose/candidates/attempts/phase13/`:
- `OeisA71524.conjecture2`: `generalMatrix`/`generalDet_eq_det`, `a = generalDet 1`,
  `generalDet m 0 = 1`, `generalDet m 1 = 1`, diagonal entries; blocked because
  `m = 1` is the open `conjecture1`.
- `OeisA119563.conjecture`: positivity, exact successor identity,
  `Coprime (a n) (a (n+1))`, oddness, `a 0 = 2` prime; blocked because
  infinitely many prime terms is open.

No batch CI round was run: a file without a complete `OMA.solution` fails the
upstream format gate by construction, so running a 20-shard workflow on it
would only burn runners. Winning tactics: none (no proof closed).

Euler odd-perfect-number staged dry-run: **not attempted**. It is a
multi-hour formalization (Euler form needs `padicValNat`/LTE machinery) with no
local Lean toolchain; staging a guess would be unverified noise.

## 5. NEXT PR MANIFEST (AWAITING SIGN-OFF)

Empty: no new candidate was CI-green, `#oma_guard`-verified and live-Step-0
clean in this phase. The two partial OEIS attempts are negative results, not
submissions.

