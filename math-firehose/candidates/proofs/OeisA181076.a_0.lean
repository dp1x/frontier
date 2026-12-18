import FormalConjectures.OEIS.«181076»

-- Problem: Hanna's exponential series for C(n+k-1, k)ⁿ — a 0
-- Upstream: formal-conjectures FormalConjectures/OEIS/181076.lean:52 (declaration OeisA181076.a_0)
-- Credit: @dhaneshpanjnani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- UNVERIFIED: no Lean toolchain on the producing host; kernel check happens only in CI.

theorem OMA.solution : type_of% @OeisA181076.a_0 := by
  first
  | rfl
  | (norm_num [OeisA181076.a, OeisA181076.hannaExp, OeisA181076.hannaLog, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_subst, PowerSeries.constantCoeff_exp]; done)
  | (norm_num [OeisA181076.a, OeisA181076.hannaExp, OeisA181076.hannaLog, PowerSeries.subst, PowerSeries.exp, PowerSeries.coeff_mk, PowerSeries.coeff_one, Finset.sum_range_succ]; done)
  | (norm_num [OeisA181076.a, OeisA181076.hannaExp, OeisA181076.hannaLog, PowerSeries.coeff_subst, PowerSeries.coeff_exp]; done)
  | (decide; done)
