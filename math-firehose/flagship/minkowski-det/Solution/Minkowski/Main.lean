import Solution.Minkowski.PSD
import Solution.Minkowski.GeomMean

open scoped Matrix Classical ComplexOrder MatrixOrder
open Matrix

namespace MinkowskiDet

lemma det_one_add_eq_prod {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.PosSemidef) :
    (1 + T).det = ((∏ i, (1 + hT.1.eigenvalues i) : ℝ) : ℂ) := by
  classical
  let lam : Fin n → ℝ := hT.1.eigenvalues
  let U : Matrix (Fin n) (Fin n) ℂ :=
    (hT.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU' : U * Uᴴ = 1 := by
    simpa [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hT.1.eigenvectorUnitary
  have hspec : T = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    have h := hT.1.spectral_theorem
    simpa [U, lam, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have hdiagone : (1 : Matrix (Fin n) (Fin n) ℂ) +
      Matrix.diagonal (fun i => (lam i : ℂ)) =
        Matrix.diagonal (fun i => ((1 + lam i : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  have hspec1 : 1 + T =
      U * Matrix.diagonal (fun i => ((1 + lam i : ℝ) : ℂ)) * Uᴴ := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = U * 1 * Uᴴ := by
      rw [Matrix.mul_one, hU']
    rw [h1, hspec, ← Matrix.add_mul, ← Matrix.mul_add, hdiagone]
  have hUUdet : U.det * Uᴴ.det = 1 := by
    have h := congrArg Matrix.det hU'
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact h
  calc (1 + T).det
      = U.det * (Matrix.diagonal (fun i => ((1 + lam i : ℝ) : ℂ))).det * Uᴴ.det := by
          rw [hspec1, Matrix.det_mul, Matrix.det_mul]
    _ = (Matrix.diagonal (fun i => ((1 + lam i : ℝ) : ℂ))).det *
          (U.det * Uᴴ.det) := by ring
    _ = (Matrix.diagonal (fun i => ((1 + lam i : ℝ) : ℂ))).det := by
          rw [hUUdet, mul_one]
    _ = ∏ i, ((1 + lam i : ℝ) : ℂ) := by rw [Matrix.det_diagonal]
    _ = ((∏ i, (1 + lam i) : ℝ) : ℂ) := by simp

theorem minkowski_det_inequality_aux {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A.det).re ^ ((n : ℝ)⁻¹) + (B.det).re ^ ((n : ℝ)⁻¹) ≤
      ((A + B).det).re ^ ((n : ℝ)⁻¹) := by
  classical
  have hAB : (A + B).PosSemidef := PosSemidef.add hA hB
  have hnonnegB : 0 ≤ (B.det).re := (psd_det_real_nonneg hB).2
  have he : (0 : ℝ) < ((n : ℝ)⁻¹) := inv_pos.mpr (by exact_mod_cast hn)
  by_cases hAz : (A.det).re = 0
  · have hsub : (A + B) - B = A := by abel
    have hXY : ((A + B) - B).PosSemidef := by
      rw [hsub]
      exact hA
    have hle : (B.det).re ≤ ((A + B).det).re := psd_sub_det_le hAB hB hXY
    rw [hAz, Real.zero_rpow (ne_of_gt he), zero_add]
    exact Real.rpow_le_rpow hnonnegB hle (le_of_lt he)
  · have hAdet_ne : A.det ≠ 0 := by
      intro h
      apply hAz
      rw [h]
      simp
    have hAunitdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet_ne
    have hAunitM : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hAunitdet
    have hAnonneg : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ A := hA.nonneg
    let S : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt A
    have hSnonneg : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ S := by simp [S]
    have hSpsd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hSnonneg
    have hSherm : S.IsHermitian := hSpsd.1
    have hSsq : S * S = A := by
      simpa [S] using CFC.sqrt_mul_sqrt_self A hAnonneg
    have hSunit : IsUnit S := by
      simpa [S] using (CFC.isUnit_sqrt_iff A hAnonneg).mpr hAunitM
    have hSunitdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
    have hSinvHerm : (S⁻¹).IsHermitian := hSherm.inv
    have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSunitdet
    have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSunitdet
    let T : Matrix (Fin n) (Fin n) ℂ := S⁻¹ * B * S⁻¹
    have hTpsd : T.PosSemidef := by
      have hTrew : T = (S⁻¹)ᴴ * B * S⁻¹ := by
        rw [hSinvHerm.eq]
      rw [hTrew]
      exact hB.conjTranspose_mul_mul_same S⁻¹
    have hSTB : S * T * S = B := by
      dsimp only [T]
      calc S * (S⁻¹ * B * S⁻¹) * S
          = S * (S⁻¹ * (B * (S⁻¹ * S))) := by simp only [Matrix.mul_assoc]
        _ = S * (S⁻¹ * B) := by rw [hSinvS, Matrix.mul_one]
        _ = (S * S⁻¹) * B := by rw [← Matrix.mul_assoc]
        _ = B := by rw [hSSinv, Matrix.one_mul]
    have hABform : S * (1 + T) * S = A + B := by
      calc S * (1 + T) * S
          = (S * 1 + S * T) * S := by rw [Matrix.mul_add]
        _ = (S + S * T) * S := by rw [Matrix.mul_one]
        _ = S * S + (S * T) * S := by rw [Matrix.add_mul]
        _ = A + B := by rw [hSsq, hSTB]
    have hAdet_c : A.det = S.det * S.det := by
      rw [← hSsq, Matrix.det_mul]
    have hBdet_c : B.det = S.det * S.det * T.det := by
      rw [← hSTB, Matrix.det_mul, Matrix.det_mul]
      ring
    have hABdet_c : (A + B).det = S.det * S.det * (1 + T).det := by
      rw [← hABform, Matrix.det_mul, Matrix.det_mul]
      ring
    have hSreal := psd_det_real_nonneg hSpsd
    have hTreal := psd_det_real_nonneg hTpsd
    have hA_re : (A.det).re = (S.det).re * (S.det).re := by
      rw [hAdet_c, Complex.mul_re, hSreal.1]
      ring
    have hB_re : (B.det).re =
        (S.det).re * (S.det).re * T.det.re := by
      rw [hBdet_c]
      simp [Complex.mul_re, hSreal.1, hTreal.1]
    have hAB_re : ((A + B).det).re =
        (S.det).re * (S.det).re *
          (∏ i : Fin n, (1 + hTpsd.1.eigenvalues i)) := by
      rw [hABdet_c, det_one_add_eq_prod hTpsd]
      rw [Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, hSreal.1]
      ring
    have hlam_nonneg : ∀ i, 0 ≤ hTpsd.1.eigenvalues i :=
      fun i => hTpsd.eigenvalues_nonneg i
    have hT_re : T.det.re = ∏ i, hTpsd.1.eigenvalues i :=
      det_re_eq_prod_eigenvalues hTpsd
    rw [hA_re, hB_re, hAB_re, hT_re]
    have hP_nonneg : 0 ≤ ∏ i, hTpsd.1.eigenvalues i :=
      Finset.prod_nonneg fun i _ => hlam_nonneg i
    have hQ_nonneg : 0 ≤ ∏ i, (1 + hTpsd.1.eigenvalues i) :=
      Finset.prod_nonneg fun i _ => by
        have := hlam_nonneg i
        linarith
    have hS2_nonneg : 0 ≤ (S.det).re * (S.det).re := mul_self_nonneg _
    have hmulP : ((S.det).re * (S.det).re *
          (∏ i, hTpsd.1.eigenvalues i)) ^ ((n : ℝ)⁻¹) =
        ((S.det).re * (S.det).re) ^ ((n : ℝ)⁻¹) *
          (∏ i, hTpsd.1.eigenvalues i) ^ ((n : ℝ)⁻¹) := by
      rw [Real.mul_rpow hS2_nonneg hP_nonneg]
    have hmulQ : ((S.det).re * (S.det).re *
          (∏ i, (1 + hTpsd.1.eigenvalues i))) ^ ((n : ℝ)⁻¹) =
        ((S.det).re * (S.det).re) ^ ((n : ℝ)⁻¹) *
          (∏ i, (1 + hTpsd.1.eigenvalues i)) ^ ((n : ℝ)⁻¹) := by
      rw [Real.mul_rpow hS2_nonneg hQ_nonneg]
    rw [hmulP, hmulQ]
    have hch := chrystal_prod hn hTpsd.1.eigenvalues hlam_nonneg
    calc ((S.det).re * (S.det).re) ^ ((n : ℝ)⁻¹) +
          ((S.det).re * (S.det).re) ^ ((n : ℝ)⁻¹) *
            (∏ i, hTpsd.1.eigenvalues i) ^ ((n : ℝ)⁻¹)
        = ((S.det).re * (S.det).re) ^ ((n : ℝ)⁻¹) *
            (1 + (∏ i, hTpsd.1.eigenvalues i) ^ ((n : ℝ)⁻¹)) := by ring
      _ ≤ ((S.det).re * (S.det).re) ^ ((n : ℝ)⁻¹) *
            (∏ i, (1 + hTpsd.1.eigenvalues i)) ^ ((n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hch (Real.rpow_nonneg hS2_nonneg _)

end MinkowskiDet
