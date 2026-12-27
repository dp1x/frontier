import Mathlib

open scoped Matrix Classical ComplexOrder MatrixOrder
open Matrix

namespace FischerOppenheim

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma det_eq_ofReal_prod_eigen {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    M.det = ((∏ i, hM.1.eigenvalues i : ℝ) : ℂ) := by
  rw [hM.1.det_eq_prod_eigenvalues]
  simp

lemma psd_det_real_nonneg {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    M.det.im = 0 ∧ 0 ≤ M.det.re := by
  classical
  have hdet := det_eq_ofReal_prod_eigen hM
  constructor
  · rw [hdet, Complex.ofReal_im]
  · rw [hdet, Complex.ofReal_re]
    exact Finset.prod_nonneg fun i _ => hM.eigenvalues_nonneg i

lemma det_re_eq_prod_eigenvalues {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    M.det.re = ∏ i, hM.1.eigenvalues i := by
  have hdet := det_eq_ofReal_prod_eigen hM
  rw [hdet, Complex.ofReal_re]

omit [DecidableEq ι] in
lemma psd_ker_iff {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (v : ι → ℂ) :
    star v ⬝ᵥ (M *ᵥ v) = 0 ↔ M *ᵥ v = 0 :=
  hM.dotProduct_mulVec_zero_iff (x := v)

omit [Fintype ι] [DecidableEq ι] in
lemma psd_hadamard {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A.hadamard B).PosSemidef := by
  exact hA.hadamard hB

lemma one_le_det_re_of_sub_one_posSemidef {T : Matrix ι ι ℂ}
    (hT : T.PosSemidef) (hTsub : (T - 1).PosSemidef) : 1 ≤ T.det.re := by
  classical
  have hlam : ∀ i, 1 ≤ hT.1.eigenvalues i := by
    intro i
    set e : ι → ℂ := fun j => (hT.1.eigenvectorBasis i).ofLp j with he
    have hnorm : star e ⬝ᵥ e = 1 := by
      have h1 := hT.1.eigenvectorBasis.orthonormal.1 i
      have hsum : (∑ j, ‖e j‖ ^ 2 : ℝ) = 1 := by
        have hsq := EuclideanSpace.norm_sq_eq (hT.1.eigenvectorBasis i)
        rw [h1] at hsq
        simpa [e, one_pow] using hsq.symm
      have hcast : star e ⬝ᵥ e = ((∑ j, ‖e j‖ ^ 2 : ℝ) : ℂ) := by
        rw [dotProduct]
        change (∑ j, star (e j) * e j) = ((∑ j, ‖e j‖ ^ 2 : ℝ) : ℂ)
        have hterm : ∀ j, star (e j) * e j = ((‖e j‖ ^ 2 : ℝ) : ℂ) := by
          intro j
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
            Complex.normSq_eq_norm_sq]
        simp_rw [hterm]
        push_cast
        simp
      rw [hcast, hsum]
      simp
    have heig : (star e ⬝ᵥ (T *ᵥ e)).re = hT.1.eigenvalues i := by
      rw [hT.1.eigenvalues_eq i]
      simp [e]
    have hnonneg_c : 0 ≤ star e ⬝ᵥ ((T - 1) *ᵥ e) :=
      hTsub.dotProduct_mulVec_nonneg e
    have hnonneg : 0 ≤ (star e ⬝ᵥ ((T - 1) *ᵥ e)).re :=
      (Complex.nonneg_iff.mp hnonneg_c).1
    have hsube : star e ⬝ᵥ ((T - 1) *ᵥ e) = star e ⬝ᵥ (T *ᵥ e) - 1 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hnorm]
    rw [hsube, Complex.sub_re, Complex.one_re, heig] at hnonneg
    linarith
  have hprod : 1 ≤ ∏ i, hT.1.eigenvalues i := by
    classical
    refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.prod_insert ha]
      have hmul := mul_le_mul (hlam a) ih (by norm_num)
        (le_trans zero_le_one (hlam a))
      simpa using hmul
  rw [det_re_eq_prod_eigenvalues hT]
  simpa using hprod

lemma psd_sub_det_le {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hXY : (X - Y).PosSemidef) : Y.det.re ≤ X.det.re := by
  classical
  have hXdet := psd_det_real_nonneg hX
  have hYdet := psd_det_real_nonneg hY
  by_cases hYzero : Y.det = 0
  · rw [hYzero]
    simpa using hXdet.2
  · have hYunitdet : IsUnit Y.det := isUnit_iff_ne_zero.mpr hYzero
    have hYnonneg : (0 : Matrix ι ι ℂ) ≤ Y := hY.nonneg
    let R : Matrix ι ι ℂ := CFC.sqrt Y
    have hRnonneg : (0 : Matrix ι ι ℂ) ≤ R := by
      simp [R]
    have hRpsd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hRnonneg
    have hRherm : R.IsHermitian := hRpsd.1
    have hRsq : R * R = Y := by
      simpa [R] using CFC.sqrt_mul_sqrt_self Y hYnonneg
    have hRunit : IsUnit R := by
      have hYunitM : IsUnit Y := (Matrix.isUnit_iff_isUnit_det Y).mpr hYunitdet
      simpa [R] using (CFC.isUnit_sqrt_iff Y hYnonneg).mpr hYunitM
    have hRunitdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hRunit
    have hRinvHerm : (R⁻¹).IsHermitian := hRherm.inv
    have hRinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRunitdet
    have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRunitdet
    let T : Matrix ι ι ℂ := R⁻¹ * X * R⁻¹
    have hTpsd : T.PosSemidef := by
      have hTrew : T = (R⁻¹)ᴴ * X * R⁻¹ := by
        rw [hRinvHerm.eq]
      rw [hTrew]
      exact hX.conjTranspose_mul_mul_same R⁻¹
    have hRYR : R⁻¹ * Y * R⁻¹ = 1 := by
      rw [← hRsq]
      calc R⁻¹ * (R * R) * R⁻¹
          = (R⁻¹ * R) * R * R⁻¹ := by rw [← Matrix.mul_assoc R⁻¹ R R]
        _ = (1 * R) * R⁻¹ := by rw [hRinvR]
        _ = R * R⁻¹ := by rw [Matrix.one_mul]
        _ = 1 := hRRinv
    have hTsub : (T - 1).PosSemidef := by
      have hcalc : T - 1 = (R⁻¹)ᴴ * (X - Y) * R⁻¹ := by
        rw [show (R⁻¹)ᴴ = R⁻¹ from hRinvHerm.eq]
        dsimp only [T]
        rw [← hRYR]
        simp only [Matrix.mul_sub, Matrix.sub_mul]
      rw [hcalc]
      exact hXY.conjTranspose_mul_mul_same R⁻¹
    have hTone := one_le_det_re_of_sub_one_posSemidef hTpsd hTsub
    have hTdet := psd_det_real_nonneg hTpsd
    have hXT : X = R * T * R := by
      dsimp only [T]
      symm
      calc R * (R⁻¹ * X * R⁻¹) * R
          = R * (R⁻¹ * (X * (R⁻¹ * R))) := by simp only [Matrix.mul_assoc]
        _ = R * (R⁻¹ * X) := by rw [hRinvR, Matrix.mul_one]
        _ = (R * R⁻¹) * X := by rw [← Matrix.mul_assoc]
        _ = X := by rw [hRRinv, Matrix.one_mul]
    have hdetX : X.det = Y.det * T.det := by
      have hYdet' : Y.det = R.det * R.det := by
        rw [← hRsq, Matrix.det_mul]
      rw [hXT, Matrix.det_mul, Matrix.det_mul, hYdet']
      ring
    have hreX : X.det.re = Y.det.re * T.det.re := by
      rw [hdetX, Complex.mul_re, hYdet.1, hTdet.1]
      ring
    rw [hreX]
    have hmul := mul_le_mul_of_nonneg_left hTone hYdet.2
    simpa using hmul

end FischerOppenheim
