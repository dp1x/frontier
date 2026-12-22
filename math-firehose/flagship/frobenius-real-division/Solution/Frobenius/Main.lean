import Solution.Frobenius.Classification

/-- Frobenius (1878): every finite-dimensional associative division algebra over `ℝ`
is isomorphic to `ℝ`, `ℂ`, or `ℍ = Quaternion ℝ`. -/
theorem frobenius_real_division_algebra
    (D : Type*) [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D] :
    Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨
      Nonempty (D ≃ₐ[ℝ] Quaternion ℝ) :=
  Frobenius.frobenius_classification (D := D)
