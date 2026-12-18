import FormalConjectures.ErdosProblems.«3»

/-!
# Candidate for `Erdos3.erdos_3.variants.gowers`

For every `k ≥ 3` there is `c > 0` with

`r k N ≪ N * (log log N) ^ (-c)`,

where `r k N = Set.IsAPOfLengthFree.maxCard k N` is the largest size of a
subset of `{1, ..., N}` free of non-trivial `k`-term arithmetic progressions
(definition in `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`).

This is Gowers' 2001 theorem, *A new proof of Szemerédi's theorem*. The
formal-conjectures file `FormalConjectures/ErdosProblems/3.lean` records the
statement with an unfinished proof, and the pinned Mathlib has neither a
Szemerédi/Gowers theorem nor any bound on `maxCard` beyond `maxCard_zero` and
`maxCard_one`.

This candidate is therefore incomplete: it reduces the target to the
pointwise analytic inequality with one admissible choice of exponent,
`c = 1`, and stops at that inequality. That inequality is exactly Gowers'
theorem and is not available as a premise here. The file is not claimed to
compile.
-/

open Asymptotics Filter

theorem OMA.solution : type_of% @Erdos3.erdos_3.variants.gowers := by
  intro k hk
  refine ⟨1, by norm_num, Asymptotics.IsBigO.of_bound 1 ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  -- Remaining goal:
  --   ‖(Erdos3.r k N : ℝ)‖ ≤ 1 * ‖(N : ℝ) * Real.log (Real.log N) ^ (-(1 : ℝ))‖
  -- i.e. `r k N ≤ N / log log N` eventually, which is Gowers' bound for
  -- `k ≥ 3`. No Mathlib or formal-conjectures premise provides it.
