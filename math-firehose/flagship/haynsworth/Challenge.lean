import Mathlib

open scoped Matrix

/-- Number of strictly positive eigenvalues of a Hermitian complex matrix. -/
noncomputable def posInertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i : ι => 0 < hM.eigenvalues i).card

/-- Number of strictly negative eigenvalues of a Hermitian complex matrix. -/
noncomputable def negInertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i : ι => hM.eigenvalues i < 0).card

/-- Number of zero eigenvalues of a Hermitian complex matrix. -/
noncomputable def zeroInertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i : ι => hM.eigenvalues i = 0).card

/-- **Haynsworth inertia additivity theorem (1968).** For a Hermitian complex block
    matrix `M = [[A, B], [Bᴴ, C]]` with `A` invertible, let `S = C - Bᴴ * A⁻¹ * B` be the
    Schur complement of `A` in `M`. Then `M` and `S` are Hermitian and the inertia triple
    `(n₊, n₋, n₀)` satisfies `In(M) = In(A) + In(S)`.
    (Valid for all `m, n : ℕ`, including `m = 0`, `n = 0`, and singular `S`.) -/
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
  sorry
