# Notes: reduction of `CarmichaelTotient.carchimaelTotient_bound.R1.H1`

Deliverable: `attempt.lean` (this directory), namespace
`OMA.R_CarmichaelTotient_carchimaelTotient_bound_R1_H1_R1`, hypotheses `H1`, `H2`,
`theorem main : H1 → H2 → OMA.R_CarmichaelTotient_carchimaelTotient_bound_R1.H1`.

## The target

`H1` of the parent reduction `reductions/CarmichaelTotient.carchimaelTotient_bound.R1.lean`
(Case I, `3 ^ 2 ∥ n` of Ford's Theorem 6):

```
∀ S : Set ℕ,
  (∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) → (6 * ∏ q ∈ T, q + 1).Prime → 6 * ∏ q ∈ T, q + 1 ∈ S) →
  (∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) → (12 * ∏ q ∈ T, q + 1).Prime → 12 * ∏ q ∈ T, q + 1 ∈ S) →
  ∃ F : Finset ℕ, (∀ p ∈ F, p ∈ S) ∧ 10 ^ (10 ^ 10) ≤ 36 * ∏ p ∈ F, p ^ 2
```

The parent step is itself a reduction hypothesis (no upstream proof); this reduction
splits it, it does not prove it.

## Meaning of the split

The only mathematical content is closure growth. If `S` is closed, `F ⊆ S` and
`P = ∏ p ∈ F, p`, then applying a rule to `T = F` gives a new element
`p ≥ 6 * P + 1` (when that number is prime), hence `P * p ≥ 6 * P ^ 2`: one level at
least squares the decimal logarithm. The final threshold on `∏ p` is the square root
of the target's: `36 * (∏ p) ^ 2 = (6 * ∏ p) ^ 2`, so the target needs
`6 * ∏ p ≥ 10 ^ (5 * 10 ^ 9)`, i.e. `∏ p ≥ 10 ^ (5 * 10 ^ 9) / 6`; starting from
`P = 7` that is about `log2(5 * 10 ^ 9 / log10 6) ≈ 33` levels.

- `H1` = the first half: some finite `F ⊆ S` with `10 ^ (10 ^ 5) ≤ ∏ p ∈ F, p`
  (`10 ^ (10 ^ 5) = 10 ^ 100000`, about 17 levels).
- `H2` = the second half: from *any* finite `F ⊆ S` with `10 ^ (10 ^ 5) ≤ ∏ p`
  reach the final bound (about 16 more levels).

`main` is pure logic: apply `H1` to get the witness, feed it to `H2`.

## Truth of H1, H2

Both are **consequences of the parent step**, so the split cannot be false if the
parent is true:

- parent `H1` → `H1`: the parent witness has `36 * P ^ 2 ≥ 10 ^ (10 ^ 10)`, so
  `6 * P ≥ 10 ^ (5 * 10 ^ 9)`, and `P ≥ 10 ^ (5 * 10 ^ 9) / 6 ≫ 10 ^ 100000`.
- parent `H1` → `H2`: `H2` is the parent conclusion under an extra hypothesis.

Conversely `H1 ∧ H2` → parent `H1` (`main`). Neither `Hk` is equivalent to the parent:
`H1` has a far smaller threshold, `H2` an extra assumption.

Rigorous status of both: **open** (as is the parent). Heuristic evidence that they are
true: the closure is heuristically infinite (at level `n` there are `2 ^ n` candidate
numbers of size about the product so far, and `2 ^ n / log` of them are expected to be
prime), and a bounded probe of the joint closure of `∅` under both rules confirms
explosive growth: with all elements capped at `10 ^ 12` it already contains at least
1129 distinct primes (the last completed round still added 509), whose full product
exceeds 4300 digits. That product is still `< 10 ^ (12 * 1129)`, far below
`10 ^ (10 ^ 5)`, so `H1` needs elements beyond `10 ^ 12` and no explicit witness is
computable today; the probe only shows there is no visible stall.

## Referee risk

- `main` is pure logic; `H1`, `H2` do not mention the target, `main`, or each other by
  name. `H2`'s assumption is a general `∀ F` statement, not `H1`'s `∃` statement.
- `H1` is strictly weaker than the target and `H2` is strictly weaker (extra
  hypothesis, same conclusion): no strictly-harder strengthening.
- Main risk: a referee may say the split merely halves the same monolithic chain.
  Defence: by the level count it moves about half the difficulty (17 vs 16 doublings),
  and each `Hk` is an independent growth claim, not a restatement.
- Second risk: both `Hk` are far beyond current computation. That is inherited from
  the parent target and is not changed by any split.

Rejected alternatives:

1. *Growth to the final threshold + arithmetic packaging.* Since
   `36 * ∏ p ^ 2 = (6 * ∏ p) ^ 2`, the growth hypothesis would be exactly equivalent
   to the target (a restatement); with `∏ p ≥ 10 ^ (5 * 10 ^ 9)` it would even be a
   strictly harder strengthening.
2. *Split the two generators.* The closures of `∅` under a single rule are tiny
   (`{7, 43}` for the `6`-rule, `{13, 157}` for the `12`-rule; the parent's
   `base_primes_case1` already proves `7, 13, 43`), so single-rule growth hypotheses
   are false.
3. *Case split `S` infinite / finite.* The infinite case is immediate: `S` is then
   unbounded, pick `p ∈ S` with `p ≥ 10 ^ (5 * 10 ^ 9)` and `F = {p}`. It moves only a
   trivial case.

## Confidence

- `main` compiles: high - only definitional unfolding and `exact`/`obtain`. No kernel
  check was run here (local Lean is disabled in this salvo; CI is the only check), but
  `math-firehose/lint.py` reports 0 violations.
- `H1` true: medium-high (heuristic; unproven).
- `H2` true: high if the parent step is true (it is implied by it); as an independent
  statement, medium-high.
- Referee acceptance of the split: medium.
