import Solution.Minkowski.Main

open scoped Matrix ComplexOrder

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem minkowski_det_inequality {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A.det).re ^ ((n : ℝ)⁻¹) + (B.det).re ^ ((n : ℝ)⁻¹) ≤
      ((A + B).det).re ^ ((n : ℝ)⁻¹) := by
  exact MinkowskiDet.minkowski_det_inequality_aux hn A B hA hB
