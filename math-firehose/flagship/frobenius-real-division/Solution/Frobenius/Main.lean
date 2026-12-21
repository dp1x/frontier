import Solution.Frobenius.Classification

/-- F26, the pinned statement. -/
theorem frobenius_real_division_algebra
    (D : Type*) [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D] :
    Nonempty (D ≃+* ℝ) ∨ Nonempty (D ≃+* ℂ) ∨ Nonempty (D ≃+* Quaternion ℝ) := by
  sorry
