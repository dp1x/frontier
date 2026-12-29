import Solution.Analytic.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem becker_stark_shafer_fink :
    (∀ x ∈ Set.Ioo 0 (Real.pi / 2),
      8 / (Real.pi ^ 2 - 4 * x ^ 2) < Real.tan x / x ∧
      Real.tan x / x < Real.pi ^ 2 / (Real.pi ^ 2 - 4 * x ^ 2)) ∧
    (∀ x ∈ Set.Ioo 0 1,
      3 * x / (2 + Real.sqrt (1 - x ^ 2)) < Real.arcsin x ∧
      Real.arcsin x < Real.pi * x / (2 + Real.sqrt (1 - x ^ 2))) ∧
    (∀ x : ℝ, x ≠ 0 → (Real.cosh x) ^ ((1 : ℝ) / 3) < Real.sinh x / x) := by
  exact Analytic.becker_stark_shafer_fink_aux
