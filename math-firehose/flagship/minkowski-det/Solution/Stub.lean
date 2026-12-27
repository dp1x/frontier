import Mathlib

open scoped Matrix ComplexOrder

/-- **Minkowski's determinant inequality** for positive semidefinite complex
matrices: `det(A)^(1/n) + det(B)^(1/n) <= det(A + B)^(1/n)`. -/
theorem minkowski_det_inequality {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A.det).re ^ ((n : ℝ)⁻¹) + (B.det).re ^ ((n : ℝ)⁻¹) ≤
      ((A + B).det).re ^ ((n : ℝ)⁻¹) := by
  sorry
