import Solution.Haynsworth.Main

open scoped Matrix

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem haynsworth_inertia {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
    (C : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hC : C.IsHermitian) (hAinv : IsUnit A.det) :
    let M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
      Matrix.fromBlocks A B Bᴴ C
    let S : Matrix (Fin n) (Fin n) ℂ := C - Bᴴ * A⁻¹ * B
    ∃ (hM : M.IsHermitian) (hS : S.IsHermitian),
      posInertia M hM = posInertia A hA + posInertia S hS ∧
      negInertia M hM = negInertia A hA + negInertia S hS ∧
      zeroInertia M hM = zeroInertia A hA + zeroInertia S hS := by
  exact Haynsworth.haynsworth_main A B C hA hC hAinv
