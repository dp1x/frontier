import FormalConjectures.OEIS.«181076»

-- Problem: Hanna's exponential series for C(n+k-1, k)ⁿ — a 4
-- Upstream: formal-conjectures FormalConjectures/OEIS/181076.lean:68 (declaration OeisA181076.a_4)
-- Credit: @dhaneshpanjnani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- UNVERIFIED: no Lean toolchain on the producing host; kernel check happens only in CI.

theorem OMA.solution : type_of% @OeisA181076.a_4 := by
  first
  | rfl
  | (norm_num [OeisA181076.a, OeisA181076.hannaExp, OeisA181076.hannaLog, PowerSeries.subst, PowerSeries.exp, PowerSeries.coeff_mk, PowerSeries.coeff_one, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]; done)
  | (norm_num [OeisA181076.a, OeisA181076.hannaExp, OeisA181076.hannaLog, PowerSeries.coeff_subst, PowerSeries.coeff_exp, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; done)
  | (norm_num [OeisA181076.a, OeisA181076.hannaExp, OeisA181076.hannaLog, PowerSeries.subst, PowerSeries.exp, PowerSeries.coeff_mk, PowerSeries.coeff_one, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.choose, Finset.Icc]; done)
  | (decide; done)
