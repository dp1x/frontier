import Mathlib

/-!
# Frobenius norm and unitary invariance

The squared Frobenius norm as the real part of `trace (Mᴴ * M)`, its invariance
under left and right multiplication by unitary matrices, and the doubly
stochastic overlap matrix for two unitary diagonalizations.
-/

namespace HoffmanWielandt

open Matrix

variable {n : ℕ}

/-- Squared Frobenius norm of a complex matrix. -/
noncomputable def frobSq (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2

theorem frobSq_eq_trace_re (M : Matrix (Fin n) (Fin n) ℂ) :
    frobSq M = (Matrix.trace (M.conjTranspose * M)).re := by
  have hterm : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := by
    intro z
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, hterm]
  rw [Finset.sum_comm]

theorem frobSq_mul_left {L M : Matrix (Fin n) (Fin n) ℂ}
    (hL : L.conjTranspose * L = 1) : frobSq (L * M) = frobSq M := by
  rw [frobSq_eq_trace_re, frobSq_eq_trace_re]
  have hcalc : (L * M).conjTranspose * (L * M) = M.conjTranspose * M := by
    rw [Matrix.conjTranspose_mul]
    calc (M.conjTranspose * L.conjTranspose) * (L * M)
        = M.conjTranspose * ((L.conjTranspose * L) * M) := by
            simp only [Matrix.mul_assoc]
      _ = M.conjTranspose * M := by rw [hL, Matrix.one_mul]
  rw [hcalc]

theorem frobSq_mul_right {M R : Matrix (Fin n) (Fin n) ℂ}
    (hR : R * R.conjTranspose = 1) : frobSq (M * R) = frobSq M := by
  rw [frobSq_eq_trace_re, frobSq_eq_trace_re]
  have hcalc : (M * R).conjTranspose * (M * R) = R.conjTranspose * (M.conjTranspose * M) * R := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have htr : Matrix.trace ((M * R).conjTranspose * (M * R)) =
      Matrix.trace (M.conjTranspose * M) := by
    rw [hcalc]
    calc Matrix.trace (R.conjTranspose * (M.conjTranspose * M) * R)
        = Matrix.trace (R * (R.conjTranspose * (M.conjTranspose * M))) := by
            rw [Matrix.trace_mul_comm (R.conjTranspose * (M.conjTranspose * M)) R]
      _ = Matrix.trace (M.conjTranspose * M) := by
            rw [← Matrix.mul_assoc R R.conjTranspose (M.conjTranspose * M), hR,
              Matrix.one_mul]
  rw [htr]

/-- For a matrix `W` with `W * Wᴴ = 1`, the squared-modulus matrix is row stochastic. -/
theorem sum_sq_row_eq_one {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W * W.conjTranspose = 1) (i : Fin n) :
    ∑ j : Fin n, ‖W i j‖ ^ 2 = 1 := by
  have hii : (W * W.conjTranspose) i i = 1 := by rw [hW]; simp
  have hii' : ∑ j : Fin n, W i j * W.conjTranspose j i = 1 := by
    simpa [Matrix.mul_apply] using hii
  calc (∑ j : Fin n, ‖W i j‖ ^ 2)
      = ∑ j : Fin n, (W i j * W.conjTranspose j i).re := by
          apply Finset.sum_congr rfl
          intro j _
          simp only [Matrix.conjTranspose_apply, Complex.star_def, mul_comm,
            Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    _ = (∑ j : Fin n, W i j * W.conjTranspose j i).re := by rw [Complex.re_sum]
    _ = (1 : ℂ).re := by rw [hii']
    _ = 1 := by simp

/-- For a matrix `W` with `Wᴴ * W = 1`, the squared-modulus matrix is column stochastic. -/
theorem sum_sq_col_eq_one {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.conjTranspose * W = 1) (j : Fin n) :
    ∑ i : Fin n, ‖W i j‖ ^ 2 = 1 := by
  have hjj : (W.conjTranspose * W) j j = 1 := by rw [hW]; simp
  have hjj' : ∑ i : Fin n, W.conjTranspose j i * W i j = 1 := by
    simpa [Matrix.mul_apply] using hjj
  calc (∑ i : Fin n, ‖W i j‖ ^ 2)
      = ∑ i : Fin n, (W.conjTranspose j i * W i j).re := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [Matrix.conjTranspose_apply, Complex.star_def, mul_comm,
            Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    _ = (∑ i : Fin n, W.conjTranspose j i * W i j).re := by rw [Complex.re_sum]
    _ = (1 : ℂ).re := by rw [hjj']
    _ = 1 := by simp

/-- The squared-modulus matrix of a unitary matrix is doubly stochastic. -/
theorem mem_doublyStochastic_of_unitary {W : Matrix (Fin n) (Fin n) ℂ}
    (hleft : W.conjTranspose * W = 1) (hright : W * W.conjTranspose = 1) :
    (fun i j : Fin n => ‖W i j‖ ^ 2) ∈ doublyStochastic ℝ (Fin n) := by
  refine (mem_doublyStochastic_iff_sum (R := ℝ) (n := Fin n)
    (M := fun i j : Fin n => ‖W i j‖ ^ 2)).mpr ⟨?_, ?_, ?_⟩
  · intro i j
    exact sq_nonneg _
  · intro i
    exact sum_sq_row_eq_one hright i
  · intro j
    exact sum_sq_col_eq_one hleft j

end HoffmanWielandt
