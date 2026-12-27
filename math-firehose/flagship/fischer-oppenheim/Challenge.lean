import Mathlib

open scoped Matrix ComplexOrder

/-- **Fischer's determinant inequality (1908)** and **Oppenheim's determinant inequality (1930)**
    for positive semidefinite complex matrices (including singular and `0×0` matrices). -/
theorem fischer_and_oppenheim :
    (∀ {m n : ℕ}
      (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
      (C : Matrix (Fin n) (Fin n) ℂ),
      (Matrix.fromBlocks A B Bᴴ C).PosSemidef →
      ((Matrix.fromBlocks A B Bᴴ C).det).re ≤ (A.det).re * (C.det).re) ∧
    (∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ),
      A.PosSemidef → B.PosSemidef →
      (A.det).re * ∏ i : Fin n, (B i i).re ≤ ((A.hadamard B).det).re) := by
  sorry
