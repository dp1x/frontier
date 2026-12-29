import Solution.Analytic.Lazarevic
import Solution.Analytic.ShaferFink
import Solution.Analytic.BeckerStark

open scoped BigOperators

namespace Analytic

theorem becker_stark_shafer_fink_aux :
    (∀ x ∈ Set.Ioo 0 (Real.pi / 2),
      8 / (Real.pi ^ 2 - 4 * x ^ 2) < Real.tan x / x ∧
      Real.tan x / x < Real.pi ^ 2 / (Real.pi ^ 2 - 4 * x ^ 2)) ∧
    (∀ x ∈ Set.Ioo 0 1,
      3 * x / (2 + Real.sqrt (1 - x ^ 2)) < Real.arcsin x ∧
      Real.arcsin x < Real.pi * x / (2 + Real.sqrt (1 - x ^ 2))) ∧
    (∀ x : ℝ, x ≠ 0 → (Real.cosh x) ^ ((1 : ℝ) / 3) < Real.sinh x / x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact becker_stark hx
  · intro x hx
    exact shafer_fink hx
  · intro x hx
    exact lazarevic hx

end Analytic
