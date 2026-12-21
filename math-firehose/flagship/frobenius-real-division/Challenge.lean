import Mathlib

/-- Frobenius (1878): every finite-dimensional associative division algebra over `ℝ`
is isomorphic to `ℝ`, `ℂ`, or `ℍ = Quaternion ℝ`. -/
theorem frobenius_real_division_algebra
    (D : Type*) [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D] :
    Nonempty (D ≃+* ℝ) ∨ Nonempty (D ≃+* ℂ) ∨ Nonempty (D ≃+* Quaternion ℝ) := by
  sorry
