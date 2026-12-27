import Mathlib

/-- **Hoffman–Wielandt inequality (1953)** for normal complex matrices:
    if `A = U * diag λ * Uᴴ` and `B = V * diag μ * Vᴴ` (unitary diagonalizations),
    there exists a permutation `σ` matching their eigenvalues such that
    `∑ i, ‖λ i - μ (σ i)‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2`. -/
theorem hoffman_wielandt {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (lam mu : Fin n → ℂ)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal lam *
      Matrix.conjTranspose (U : Matrix (Fin n) (Fin n) ℂ))
    (hB : B = (V : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal mu *
      Matrix.conjTranspose (V : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ σ : Equiv.Perm (Fin n),
      ∑ i : Fin n, ‖lam i - mu (σ i)‖ ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, ‖A i j - B i j‖ ^ 2 := by
  sorry
