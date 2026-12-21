# Phase 17 report - reduction harvest, slow-batch, flagship scout (2026-12-21)

Branch `feat/math-firehose`. In-session waves only; no timer automations.

## 1. Prior PRs

| PR | target | upstream state | CI | comments / reviews |
|---|---|---|---|---|
| #327658 | PartitionParity.subbarao.odd.R2.H1.R1 | OPEN | check: SUCCESS (2026-12-20) | none |
| #327660 | PerfectNumbers.odd_perfect_number.lower_bound.R2.H2.R1 | OPEN | check: SUCCESS (2026-12-20) | none |
| #331726 | CarmichaelTotient.carchimaelTotient_bound.R1.H1.R1 | OPEN | check: SUCCESS (2026-12-21 12:43Z) | none |
| #331729 | Green14.W_3_20.R2.H2.R1 | OPEN | check: SUCCESS (2026-12-21 12:44Z) | none |
| #331869 | LovaszConjecture...dense.R1.H1.R1 | OPEN | check: SUCCESS (2026-12-21 13:11Z) | none |

No merges. #331869's CI is now resolved green. No referee or bot feedback on any PR,
so there was nothing to tune from upstream; the Gate-3 self-audit below is our own.

Gate-3 self-audit under the tightened rule (existing PRs predate it):

- STRONG: #327658 (Radu propagation step vs Kolberg odd unboundedness),
  #327660 (Euler decomposition + size bound + factor-count bound),
  #331869 (Dirac regime vs the CHM regime, split at Dirac's named threshold).
- FLAGGED: #331726 splits closure growth at an arbitrary numeric midpoint
  `10^(10^5)` (the two halves are the same growth mechanism), and #331729 is a
  case split on whether a 20-AP inside the window contains the witness
  (interior/boundary). Both would be rejected by the tightened Gate 3 if opened
  today. They are left open pending the human's decision; no upstream feedback
  exists yet.

## 2. Slow-batch `Green14.W_3_19.R3.H2.R1`

- Gate 1: PASS - `live_target_check(Green14.W_3_19.R3.H2, for_reduction=True)` = clean.
- Gate 3: FAIL - the H1/H2 split is the seven forbidden residue pairs partitioned by
  the first residue (8 vs 11); same exclusion schema, no distinct mechanism.
- No CI round was spent on the 502 KB parent; no PR. Reason recorded in
  `math-firehose/candidates/slow-batch/REJECTED-GATE3.md`.

## 3. Waves

Upstream reductions tree at `9e073af7`: 40,019 reduction files, 25,073 leaves,
12,116 near-root leaves (depth <= 3) under 6,993 roots that are neither in
`/api/solved` nor in the 79,726-file `proofs/` index.

| wave | parents scanned | clean locked | CI green | Gate-3 passed | sniped | auto-PRs | CI runs |
|---|---|---|---|---|---|---|---|
| 1 | 120 small near-root parents sampled from 1,680 | 1 of 12 H targets live-checked | 0 | 0 | 0 | 0 | - |
| 2 | 12 local/nearby near-root H targets | 5 of 12 clean | 0 | 0 | 0 | 0 | - |

Wave 1 clean target: `wp-solving-the-happy-ending-problem-for-arbitrary-n.R1.H3`,
which is the open Erdos-Szekeres upper bound itself - no decomposition can be
written without a research contribution, so it was not attempted.
Wave 2 clean targets: `PartitionParity.subbarao.odd.R2.H2` (Ono-Radu),
`SnakeInBox.snake_small_dimensions.R2.H2` (upper bounds),
`CarmichaelTotient.carchimaelTotient_bound.R1.H2` (same growth argument as the
already-submitted H1), `PoincareConjecture...smooth_for_three.R1.H1` (the
topological Poincare conjecture) and `KaplanskyUInvariant...two_pow_add_one.R1.H1`
(Izhboldin's u-invariant-9 theorem). Each is research-level, or would need an
arbitrary range/threshold split that Gate 3 rejects; the two named theorems are
far beyond a session-sized reduction. Total across the waves: 24 H targets
checked, 6 clean (25% on this deliberately local-biased sample).

## 4. New auto-PRs

0 / 22 remaining slots. No candidate passed the tightened Gate 3, so no CI round
was burned and no upstream PR was opened. The 5-gate rule is working as intended:
the reduction frontier is contested (~8-10% clean) and the clean remainder is
research-level.

## 5. Flagship standalone theorem shortlist

Merged from the two read-only scouts (full detail in
`flagship-scout-combinatorics-2026-12-21.md` and
`flagship-scout-algebra-2026-12-21.md`).

| Theorem | source/paper | why tractable in Mathlib | est. Lean lines | why portfolio-worthy |
|---|---|---|---|---|
| Ellenberg-Gijswijt cap-set bound | arXiv:1605.09223; Ann. of Math. 185 (2017) | polynomial method: `MvPolynomial (Fin n) (ZMod 3)`, `Nat.multinomial`, finite sums and rank; no deep external input | 900-1400 | 2016 headline result, exact finite statement, plausibly the first full formalisation |
| Brooks' theorem | Brooks, Proc. Cambridge Philos. Soc. 37 (1941) | `SimpleGraph.Colorable`, `Connected`, `maxDegree`, walks and greedy colouring already at the pin; no Brooks module exists | 450-800 | named textbook theorem and a visible gap in Mathlib colouring |
| Matrix-tree theorem | Kirchhoff (1847) | `SimpleGraph.lapMatrix`, `Matrix.det`, `Subgraph`, `Finset`; proof `L = B * B^T` + Cauchy-Binet; the theorem is absent from `LapMatrix.lean` | 400-700 | fundamental graph/linear-algebra identity with many downstream uses |
| Mason-Stothers theorem | Mason (1984); Stothers (1981) | `Polynomial.radical`, `Wronskian`, derivative, `natDegree`, `IsCoprime` all at the pin; one-page Wronskian proof | 400-700 | function-field abc with the FLT-over-K[X] corollary; compact and self-contained |
| Bollobas set-pairs inequality | Bollobas, Acta Math. Acad. Sci. Hungar. 16 (1965) | Katona's permutation-counting proof needs only `Equiv.Perm`, `Fintype.card_perm`, `Nat.choose`, `Rat`; absent from `SetFamily/Intersecting.lean` | 220-400 | small master lemma implying EKR/skew EKR; the lowest-risk first flagship |

Next tier (also in the scout files): Dvir's finite-field Kakeya (arXiv:0803.2336, 450-750 lines), Wedderburn's little theorem (550-850, absence least certain), Kronecker's roots-of-unity theorem (400-700). All candidates carry the scouts' evidence labels; absence checks are module-tree level, so a Loogle/`#check` pass at the pin is the first step before scoping any repo.

## 6. System health and PID audit

- Free RAM: 2.35 GB at start, minimum 1.34 GB observed (four readings below 2.0 GB,
  so no further harvest wave was launched; the only background work was the
  flagship scout, an LLM call with no local compute). 0 waves aborted mid-CI.
- `R:` at close: 2.71 GB free / 1.29 GB used; `R:\firehose` 75.5 MiB (cap 512 MiB;
  the fetched peek cache was deleted). `cap_ok: true`.
- PIDs: no background firehose child processes were spawned in this session; the
  existing ledger has no running entries; 0 broad kills (`pids reap` not needed).
