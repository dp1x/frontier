import FormalConjectures.OEIS.«158110»

-- Problem: Exponentials of $\sum_{n \ge 1} q^{n^m} x^n / n$ -- a 0
-- Upstream: formal-conjectures FormalConjectures/OEIS/158110.lean:53 (declaration OeisA158110.a_0)
-- Credit: @salvo-a4
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- UNVERIFIED: no Lean toolchain on the producing host; kernel check happens only in CI.

theorem OMA.solution : type_of% @OeisA158110.a_0 := by
  first
  | rfl
  | decide
  | (simp [OeisA158110.a, OeisA158110.logSeries]; done)
  | (norm_num [OeisA158110.a, OeisA158110.logSeries]; done)
  | (dsimp only [OeisA158110.a, OeisA158110.logSeries]; norm_num)
  | (simp [OeisA158110.a, OeisA158110.logSeries, PowerSeries.subst, PowerSeries.exp]; norm_num)
  | (norm_num [OeisA158110.a, OeisA158110.logSeries, PowerSeries.subst, PowerSeries.exp]; done)
  | (aesop)
