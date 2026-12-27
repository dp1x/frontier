import Mathlib

open scoped Matrix Classical
open Matrix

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

namespace Haynsworth

/-- Real quadratic form `Re(vᴴ M v)` of a complex matrix. -/
noncomputable def quadR {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ (M *ᵥ v)).re

lemma quadR_zero {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : quadR M 0 = 0 := by
  simp [quadR]

lemma re_star_mul_ofReal_mul (z : ℂ) (r : ℝ) :
    (star z * ((r : ℂ) * z)).re = r * ‖z‖ ^ 2 := by
  have hz : (star z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hcomm : star z * ((r : ℂ) * z) = (r : ℂ) * (star z * z) := by ring
  rw [hcomm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hz]
  ring

lemma quadR_conj_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (d : ι → ℝ) (v : ι → ℂ) :
    quadR (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) v =
      ∑ i, d i * ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
  set w : ι → ℂ := Uᴴ *ᵥ v with hw
  have hv : U *ᵥ w = v := by
    rw [hw, mulVec_mulVec, hU', one_mulVec]
  have hmul : (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) *ᵥ (U *ᵥ w)
      = U *ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ w) := by
    calc (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) *ᵥ (U *ᵥ w)
        = (U * Matrix.diagonal (fun i => (d i : ℂ))) *ᵥ
            (Uᴴ *ᵥ (U *ᵥ w)) :=
          (mulVec_mulVec (U *ᵥ w) (U * Matrix.diagonal (fun i => (d i : ℂ))) Uᴴ).symm
      _ = (U * Matrix.diagonal (fun i => (d i : ℂ))) *ᵥ
            ((Uᴴ * U) *ᵥ w) := by
          rw [mulVec_mulVec w Uᴴ U]
      _ = (U * Matrix.diagonal (fun i => (d i : ℂ))) *ᵥ w := by
          rw [hU, one_mulVec]
      _ = U *ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ w) :=
          (mulVec_mulVec w U (Matrix.diagonal (fun i => (d i : ℂ)))).symm
  have hrew : star v ⬝ᵥ ((U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) *ᵥ v)
      = ∑ i, star (w i) * ((d i : ℂ) * w i) := by
    rw [← hv, hmul, star_mulVec, dotProduct_mulVec]
    simp [vecMul_vecMul, hU, dotProduct, mulVec_diagonal]
  unfold quadR
  rw [hrew, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => re_star_mul_ofReal_mul (w i) (d i)

noncomputable abbrev eigU {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : Matrix ι ι ℂ :=
  (hM.eigenvectorUnitary : Matrix ι ι ℂ)

lemma eigU_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (eigU hM)ᴴ * eigU hM = 1 := by
  simpa [eigU, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
    Unitary.coe_star_mul_self hM.eigenvectorUnitary

lemma eigU_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    eigU hM * (eigU hM)ᴴ = 1 := by
  simpa [eigU, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
    Unitary.coe_mul_star_self hM.eigenvectorUnitary

lemma quadR_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (v : ι → ℂ) :
    quadR M v = ∑ i, hM.eigenvalues i * ‖((eigU hM)ᴴ *ᵥ v) i‖ ^ 2 := by
  set U : Matrix ι ι ℂ := eigU hM with hUdef
  set lam : ι → ℝ := hM.eigenvalues with hlamdef
  have hU : Uᴴ * U = 1 := by simpa [U] using eigU_conjTranspose_mul hM
  have hU' : U * Uᴴ = 1 := by simpa [U] using eigU_mul_conjTranspose hM
  have hspec : M = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    have h := hM.spectral_theorem
    simpa [U, lam, eigU, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  change quadR M v = ∑ i, lam i * ‖(Uᴴ *ᵥ v) i‖ ^ 2
  rw [hspec]
  exact quadR_conj_diag hU hU' lam v

/-- Extend a function on a subtype by zero. -/
noncomputable def extendZero {ι : Type*} (s : Set ι) : (s → ℂ) →ₗ[ℂ] (ι → ℂ) := by
  classical
  exact
    { toFun := fun g i => if h : i ∈ s then g ⟨i, h⟩ else 0
      map_add' := by
        intro g h
        funext i
        by_cases hi : i ∈ s <;> simp [hi]
      map_smul' := by
        intro c g
        funext i
        by_cases hi : i ∈ s <;> simp [hi] }

/-- Matrix action on functions supported in `s`, extended by zero. -/
noncomputable def supportMap {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) (s : Set ι) :
    (s → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  (Matrix.mulVecLin U).comp (extendZero s)

lemma supportMap_apply {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) (s : Set ι) (g : s → ℂ) :
    supportMap U s g = U *ᵥ extendZero s g := by
  simp [supportMap]

lemma supportMap_injective {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) (s : Set ι) : Function.Injective (supportMap U s) := by
  intro g h hgh
  have hgh' : U *ᵥ extendZero s g = U *ᵥ extendZero s h := by
    simpa [supportMap_apply] using hgh
  have h1 : Uᴴ *ᵥ (U *ᵥ extendZero s g) = Uᴴ *ᵥ (U *ᵥ extendZero s h) := by
    rw [hgh']
  simp only [mulVec_mulVec, hU, one_mulVec] at h1
  funext i
  have hi := congrFun h1 i.1
  simpa [extendZero, i.2] using hi

lemma finrank_range_supportMap {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) (s : Set ι) [Fintype s] :
    Module.finrank ℂ (LinearMap.range (supportMap U s)) = Fintype.card s := by
  rw [LinearMap.finrank_range_of_inj (supportMap_injective hU s)]
  simp

lemma quadR_eigen_supportMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (s : Set ι) (g : s → ℂ) :
    quadR M (supportMap (eigU hM) s g) =
      ∑ i : ι, hM.eigenvalues i * ‖(extendZero s g) i‖ ^ 2 := by
  have hU : (eigU hM)ᴴ * eigU hM = 1 := eigU_conjTranspose_mul hM
  have hw : supportMap (eigU hM) s g = eigU hM *ᵥ extendZero s g := supportMap_apply _ _ _
  rw [hw, quadR_eq_sum_eigenvalues hM]
  have hUX : (eigU hM)ᴴ *ᵥ (eigU hM *ᵥ extendZero s g) = extendZero s g := by
    rw [mulVec_mulVec, hU, one_mulVec]
  simp only [hUX]

lemma posInertia_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    posInertia M hM ≤ Fintype.card ι := by
  unfold posInertia
  simpa using Finset.card_filter_le (Finset.univ : Finset ι)
    (fun i : ι => 0 < hM.eigenvalues i)

lemma negInertia_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    negInertia M hM ≤ Fintype.card ι := by
  unfold negInertia
  simpa using Finset.card_filter_le (Finset.univ : Finset ι)
    (fun i : ι => hM.eigenvalues i < 0)

end Haynsworth
