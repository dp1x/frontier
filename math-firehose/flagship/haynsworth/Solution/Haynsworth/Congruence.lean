import Solution.Haynsworth.Subspaces

open scoped Matrix Classical
open Matrix

namespace Haynsworth

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma quadR_conj (P M : Matrix ι ι ℂ) (v : ι → ℂ) :
    quadR (Pᴴ * M * P) v = quadR M (P *ᵥ v) := by
  unfold quadR
  congr 1
  calc star v ⬝ᵥ (Pᴴ * M * P) *ᵥ v
      = (star v ᵥ* (Pᴴ * M * P)) ⬝ᵥ v := dotProduct_mulVec _ _ _
    _ = (((star v ᵥ* Pᴴ) ᵥ* M) ᵥ* P) ⬝ᵥ v := by
          rw [← vecMul_vecMul, ← vecMul_vecMul]
    _ = ((star v ᵥ* Pᴴ) ᵥ* M) ⬝ᵥ (P *ᵥ v) := (dotProduct_mulVec _ _ _).symm
    _ = (star v ᵥ* Pᴴ) ⬝ᵥ M *ᵥ (P *ᵥ v) := (dotProduct_mulVec _ _ _).symm
    _ = star (P *ᵥ v) ⬝ᵥ M *ᵥ (P *ᵥ v) := by rw [← star_mulVec]

noncomputable def mulVecEquiv (P : Matrix ι ι ℂ) (hP : IsUnit P.det) :
    (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) where
  toFun v := P *ᵥ v
  invFun v := P⁻¹ *ᵥ v
  left_inv v := by
    change P⁻¹ *ᵥ (P *ᵥ v) = v
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul P hP, one_mulVec]
  right_inv v := by
    change P *ᵥ (P⁻¹ *ᵥ v) = v
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv P hP, one_mulVec]
  map_add' v w := by simp [Matrix.mulVec_add]
  map_smul' c v := by simp [Matrix.mulVec_smul]

lemma posInertia_conj (P : Matrix ι ι ℂ) (hP : IsUnit P.det)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    posInertia (Pᴴ * M * P) (isHermitian_conjTranspose_mul_mul P hM) =
      posInertia M hM := by
  let M' : Matrix ι ι ℂ := Pᴴ * M * P
  have hM' : M'.IsHermitian := isHermitian_conjTranspose_mul_mul P hM
  let T := mulVecEquiv P hP
  apply le_antisymm
  · obtain ⟨W, hW, hrank⟩ := exists_posSubspace_finrank hM'
    let W' : Submodule ℂ (ι → ℂ) := W.map (T : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    have hW' : ∀ v ∈ W', v ≠ 0 → 0 < quadR M v := by
      intro v hv hv0
      obtain ⟨w, hwW, rfl⟩ := hv
      have hw0 : w ≠ 0 := by
        intro hw
        apply hv0
        rw [hw]
        simp [T, mulVecEquiv]
      have hquad : quadR M (T w) = quadR M' w := by
        change quadR M (P *ᵥ w) = quadR M' w
        rw [quadR_conj]
      rw [hquad]
      exact hW w hwW hw0
    have hfin : Module.finrank ℂ W' = posInertia M' hM' := by
      rw [LinearEquiv.finrank_map_eq T W]
      exact hrank
    have hle := posInertia_bound_of_posDefSubspace hM hW'
    calc posInertia M' hM' = Module.finrank ℂ W' := hfin.symm
      _ ≤ posInertia M hM := hle
  · obtain ⟨W, hW, hrank⟩ := exists_posSubspace_finrank hM
    let W' : Submodule ℂ (ι → ℂ) := W.map (T.symm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    have hW' : ∀ v ∈ W', v ≠ 0 → 0 < quadR M' v := by
      intro v hv hv0
      obtain ⟨w, hwW, rfl⟩ := hv
      have hw0 : w ≠ 0 := by
        intro hw
        apply hv0
        rw [hw]
        simp [T, mulVecEquiv]
      have hquad : quadR M' (T.symm w) = quadR M w := by
        rw [quadR_conj]
        have hback : P *ᵥ (T.symm w) = w := by
          change P *ᵥ (P⁻¹ *ᵥ w) = w
          rw [mulVec_mulVec, Matrix.mul_nonsing_inv P hP, one_mulVec]
        rw [hback]
      rw [hquad]
      exact hW w hwW hw0
    have hfin : Module.finrank ℂ W' = posInertia M hM := by
      rw [LinearEquiv.finrank_map_eq T.symm W]
      exact hrank
    have hle := posInertia_bound_of_posDefSubspace hM' hW'
    calc posInertia M hM = Module.finrank ℂ W' := hfin.symm
      _ ≤ posInertia M' hM' := hle

lemma negInertia_conj (P : Matrix ι ι ℂ) (hP : IsUnit P.det)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    negInertia (Pᴴ * M * P) (isHermitian_conjTranspose_mul_mul P hM) =
      negInertia M hM := by
  let M' : Matrix ι ι ℂ := Pᴴ * M * P
  have hM' : M'.IsHermitian := isHermitian_conjTranspose_mul_mul P hM
  let T := mulVecEquiv P hP
  apply le_antisymm
  · obtain ⟨W, hW, hrank⟩ := exists_negSubspace_finrank hM'
    let W' : Submodule ℂ (ι → ℂ) := W.map (T : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    have hW' : ∀ v ∈ W', v ≠ 0 → quadR M v < 0 := by
      intro v hv hv0
      obtain ⟨w, hwW, rfl⟩ := hv
      have hw0 : w ≠ 0 := by
        intro hw
        apply hv0
        rw [hw]
        simp [T, mulVecEquiv]
      have hquad : quadR M (T w) = quadR M' w := by
        change quadR M (P *ᵥ w) = quadR M' w
        rw [quadR_conj]
      rw [hquad]
      exact hW w hwW hw0
    have hfin : Module.finrank ℂ W' = negInertia M' hM' := by
      rw [LinearEquiv.finrank_map_eq T W]
      exact hrank
    have hle := negInertia_bound_of_negDefSubspace hM hW'
    calc negInertia M' hM' = Module.finrank ℂ W' := hfin.symm
      _ ≤ negInertia M hM := hle
  · obtain ⟨W, hW, hrank⟩ := exists_negSubspace_finrank hM
    let W' : Submodule ℂ (ι → ℂ) := W.map (T.symm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    have hW' : ∀ v ∈ W', v ≠ 0 → quadR M' v < 0 := by
      intro v hv hv0
      obtain ⟨w, hwW, rfl⟩ := hv
      have hw0 : w ≠ 0 := by
        intro hw
        apply hv0
        rw [hw]
        simp [T, mulVecEquiv]
      have hquad : quadR M' (T.symm w) = quadR M w := by
        rw [quadR_conj]
        have hback : P *ᵥ (T.symm w) = w := by
          change P *ᵥ (P⁻¹ *ᵥ w) = w
          rw [mulVec_mulVec, Matrix.mul_nonsing_inv P hP, one_mulVec]
        rw [hback]
      rw [hquad]
      exact hW w hwW hw0
    have hfin : Module.finrank ℂ W' = negInertia M hM := by
      rw [LinearEquiv.finrank_map_eq T.symm W]
      exact hrank
    have hle := negInertia_bound_of_negDefSubspace hM' hW'
    calc negInertia M hM = Module.finrank ℂ W' := hfin.symm
      _ ≤ negInertia M' hM' := hle

lemma inertia_total (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
    posInertia M hM + negInertia M hM + zeroInertia M hM = Fintype.card ι := by
  classical
  set s1 : Finset ι := Finset.univ.filter (fun i : ι => 0 < hM.eigenvalues i) with hs1
  set s2 : Finset ι := Finset.univ.filter (fun i : ι => hM.eigenvalues i < 0) with hs2
  set s3 : Finset ι := Finset.univ.filter (fun i : ι => hM.eigenvalues i = 0) with hs3
  have hdisj12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp [hs1, hs2] at h1 h2
    linarith
  have hdisj123 : Disjoint (s1 ∪ s2) s3 := by
    rw [Finset.disjoint_left]
    intro i h1 h3
    simp [hs1, hs2, hs3] at h1 h3
    rcases h1 with h1 | h1 <;> linarith
  have hcover : s1 ∪ s2 ∪ s3 = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      rcases lt_trichotomy (hM.eigenvalues i) 0 with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
  have hcard := congrArg Finset.card hcover
  rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12,
    Finset.card_univ] at hcard
  unfold posInertia negInertia zeroInertia
  change s1.card + s2.card + s3.card = Fintype.card ι
  omega

lemma zeroInertia_conj (P : Matrix ι ι ℂ) (hP : IsUnit P.det)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    zeroInertia (Pᴴ * M * P) (isHermitian_conjTranspose_mul_mul P hM) =
      zeroInertia M hM := by
  have htot' := inertia_total (Pᴴ * M * P) (isHermitian_conjTranspose_mul_mul P hM)
  have htot := inertia_total M hM
  have hpos := posInertia_conj P hP hM
  have hneg := negInertia_conj P hP hM
  omega

end Haynsworth
