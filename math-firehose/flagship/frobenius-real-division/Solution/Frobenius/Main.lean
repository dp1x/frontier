import Solution.Frobenius.Classification

/-- F26, the pinned statement. -/
theorem frobenius_real_division_algebra
    (D : Type*) [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D] :
    Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨
      Nonempty (D ≃ₐ[ℝ] Quaternion ℝ) := by
  sorry
