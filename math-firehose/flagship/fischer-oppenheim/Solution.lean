import Solution.FischerOppenheim.Main

open scoped Matrix ComplexOrder

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem fischer_and_oppenheim :
    (∀ {m n : ℕ}
      (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
      (C : Matrix (Fin n) (Fin n) ℂ),
      (Matrix.fromBlocks A B Bᴴ C).PosSemidef →
      ((Matrix.fromBlocks A B Bᴴ C).det).re ≤ (A.det).re * (C.det).re) ∧
    (∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ),
      A.PosSemidef → B.PosSemidef →
      (A.det).re * ∏ i : Fin n, (B i i).re ≤ ((A.hadamard B).det).re) := by
  exact FischerOppenheim.fischer_and_oppenheim_aux
