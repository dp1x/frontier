import Solution.FischerOppenheim.SchurProduct

open scoped Matrix Classical ComplexOrder MatrixOrder
open Matrix

namespace FischerOppenheim

variable {m n : ℕ}

lemma exists_schur_congruence (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hAinv : IsUnit A.det) :
    ∃ P : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ,
      Pᴴ * Matrix.fromBlocks A B Bᴴ C * P =
        Matrix.fromBlocks A 0 0 (C - Bᴴ * A⁻¹ * B) ∧ P.det = 1 := by
  classical
  have hAinvH : (A⁻¹).IsHermitian := hA.inv
  let P : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (-(A⁻¹ * B)) 0 1
  refine ⟨P, ?_, ?_⟩
  · have hP' : Pᴴ = Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0
        (-(Bᴴ * A⁻¹)) (1 : Matrix (Fin n) (Fin n) ℂ) := by
      simp [P, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_mul, hAinvH.eq]
    rw [hP']
    dsimp only [P]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
        add_zero]
    · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
        add_zero, Matrix.mul_neg, Matrix.mul_nonsing_inv_cancel_left A B hAinv,
        neg_add_cancel]
    · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
        add_zero, Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAinv,
        neg_add_cancel]
    · have hU21 : (-(Bᴴ * A⁻¹)) * A + (1 : Matrix (Fin n) (Fin n) ℂ) * Bᴴ = 0 := by
        rw [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul A hAinv, Matrix.mul_one, neg_add_cancel]
      have hU22 : (-(Bᴴ * A⁻¹)) * B + (1 : Matrix (Fin n) (Fin n) ℂ) * C =
          C - Bᴴ * A⁻¹ * B := by
        rw [Matrix.neg_mul, Matrix.one_mul, sub_eq_add_neg]
        exact add_comm _ _
      rw [hU21, hU22, Matrix.zero_mul, Matrix.mul_one, zero_add]
  · simp [P]

lemma fischer_posSemidef (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin n) ℂ)
    (hM : (Matrix.fromBlocks A B Bᴴ C).PosSemidef) :
    ((Matrix.fromBlocks A B Bᴴ C).det).re ≤ (A.det).re * (C.det).re := by
  classical
  have hA : A.PosSemidef := by
    have hEq : (Matrix.fromBlocks A B Bᴴ C).submatrix
        (Sum.inl : Fin m → Fin m ⊕ Fin n)
        (Sum.inl : Fin m → Fin m ⊕ Fin n) = A := by
      ext i j
      simp [Matrix.submatrix_apply]
    have h := hM.submatrix (Sum.inl : Fin m → Fin m ⊕ Fin n)
    rwa [hEq] at h
  have hC : C.PosSemidef := by
    have hEq : (Matrix.fromBlocks A B Bᴴ C).submatrix
        (Sum.inr : Fin n → Fin m ⊕ Fin n)
        (Sum.inr : Fin n → Fin m ⊕ Fin n) = C := by
      ext i j
      simp [Matrix.submatrix_apply]
    have h := hM.submatrix (Sum.inr : Fin n → Fin m ⊕ Fin n)
    rwa [hEq] at h
  by_cases hAdet : A.det = 0
  · obtain ⟨v, hv0, hAv⟩ :=
      (Matrix.exists_mulVec_eq_zero_iff (M := A)).mpr hAdet
    let u : Fin m ⊕ Fin n → ℂ := Sum.elim v 0
    have hu0 : u ≠ 0 := by
      intro hu
      apply hv0
      funext i
      have := congrFun hu (Sum.inl i)
      simpa [u] using this
    have hquad0 : star u ⬝ᵥ (Matrix.fromBlocks A B Bᴴ C) *ᵥ u = 0 := by
      rw [Matrix.fromBlocks_mulVec]
      simp [u, hAv, dotProduct, Fintype.sum_sum_type]
    have hMu : (Matrix.fromBlocks A B Bᴴ C) *ᵥ u = 0 :=
      (psd_ker_iff hM u).mp hquad0
    have hMdet : (Matrix.fromBlocks A B Bᴴ C).det = 0 := by
      have hEx : ∃ w : Fin m ⊕ Fin n → ℂ, w ≠ 0 ∧
          (Matrix.fromBlocks A B Bᴴ C) *ᵥ w = 0 := ⟨u, hu0, hMu⟩
      exact (Matrix.exists_mulVec_eq_zero_iff
        (M := Matrix.fromBlocks A B Bᴴ C)).mp hEx
    rw [hAdet, hMdet]
    simp
  · have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet
    obtain ⟨P, hPMP, hPdet⟩ := exists_schur_congruence A B C hA.1 hAunit
    let S : Matrix (Fin n) (Fin n) ℂ := C - Bᴴ * A⁻¹ * B
    have hblock : (Matrix.fromBlocks A 0 0 S).PosSemidef := by
      rw [← hPMP]
      exact hM.conjTranspose_mul_mul_same P
    have hS : S.PosSemidef := by
      have hEq : (Matrix.fromBlocks A 0 0 S).submatrix
          (Sum.inr : Fin n → Fin m ⊕ Fin n)
          (Sum.inr : Fin n → Fin m ⊕ Fin n) = S := by
        ext i j
        simp [Matrix.submatrix_apply]
      have h := hblock.submatrix (Sum.inr : Fin n → Fin m ⊕ Fin n)
      rwa [hEq] at h
    have hBAB : (Bᴴ * A⁻¹ * B).PosSemidef := by
      have h := hA.inv.conjTranspose_mul_mul_same B
      simpa [S] using h
    have hCS : (C - S).PosSemidef := by
      simpa [S, sub_sub_cancel] using hBAB
    have hSle : S.det.re ≤ C.det.re := psd_sub_det_le hC hS hCS
    have hdetM : (Matrix.fromBlocks A B Bᴴ C).det = A.det * S.det := by
      have h := congrArg Matrix.det hPMP
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hPdet] at h
      simpa [Matrix.det_fromBlocks_zero₂₁] using h
    have hMdet_re : (Matrix.fromBlocks A B Bᴴ C).det.re = A.det.re * S.det.re := by
      rw [hdetM, Complex.mul_re, (psd_det_real_nonneg hA).1,
        (psd_det_real_nonneg hS).1]
      ring
    rw [hMdet_re]
    exact mul_le_mul_of_nonneg_left hSle (psd_det_real_nonneg hA).2

end FischerOppenheim
