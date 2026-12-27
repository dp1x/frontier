import Solution.Haynsworth.Quad

open scoped Matrix Classical
open Matrix

namespace Haynsworth

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma exists_posSubspace_finrank {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    ∃ W : Submodule ℂ (ι → ℂ),
      (∀ v ∈ W, v ≠ 0 → 0 < quadR M v) ∧
      Module.finrank ℂ W = posInertia M hM := by
  classical
  let s : Set ι := {i : ι | 0 < hM.eigenvalues i}
  let W : Submodule ℂ (ι → ℂ) := LinearMap.range (supportMap (eigU hM) s)
  refine ⟨W, ?_, ?_⟩
  · intro v hv hv0
    obtain ⟨g, rfl⟩ := hv
    have hg0 : g ≠ 0 := by
      intro hg
      apply hv0
      simp [supportMap_apply, hg]
    rw [quadR_eigen_supportMap hM s g]
    apply Finset.sum_pos'
    · intro i _
      by_cases hi : 0 < hM.eigenvalues i
      · exact mul_nonneg (le_of_lt hi) (sq_nonneg _)
      · have hi' : i ∉ s := by simp [s, hi]
        have hzero : extendZero s g i = 0 := by simp [extendZero, hi']
        rw [hzero]
        simp
    · have hnex : ∃ j : s, g j ≠ 0 := by
        by_contra h
        apply hg0
        funext i
        by_contra hi
        exact h ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hnex
      refine ⟨j.1, Finset.mem_univ _, ?_⟩
      have hjmem : j.1 ∈ s := j.2
      have hw : extendZero s g j.1 = g j := by simp [extendZero, hjmem]
      have hlam : 0 < hM.eigenvalues j.1 := hjmem
      have hnorm : 0 < ‖g j‖ ^ 2 := by
        have hpos : 0 < ‖g j‖ := norm_pos_iff.mpr hj
        exact pow_pos hpos 2
      simpa [hw] using mul_pos hlam hnorm
  · change Module.finrank ℂ (LinearMap.range (supportMap (eigU hM) s)) = posInertia M hM
    rw [finrank_range_supportMap (eigU_conjTranspose_mul hM) s]
    have hposSub : Fintype.card s = posInertia M hM := by
      have h1 : Fintype.card s = (Finset.univ.filter fun i : ι => i ∈ s).card := by
        simpa using (Fintype.card_subtype (fun i : ι => i ∈ s))
      rw [h1]
      have hmem : (Finset.univ.filter fun i : ι => i ∈ s) =
          Finset.univ.filter (fun i : ι => 0 < hM.eigenvalues i) := by
        ext i; simp [s]
      rw [hmem, posInertia]
    exact hposSub

lemma exists_nonposSubspace_finrank {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    ∃ Z : Submodule ℂ (ι → ℂ),
      (∀ v ∈ Z, quadR M v ≤ 0) ∧
      Module.finrank ℂ Z = Fintype.card ι - posInertia M hM := by
  classical
  let s : Set ι := {i : ι | ¬ 0 < hM.eigenvalues i}
  let Z : Submodule ℂ (ι → ℂ) := LinearMap.range (supportMap (eigU hM) s)
  refine ⟨Z, ?_, ?_⟩
  · intro v hv
    obtain ⟨g, rfl⟩ := hv
    rw [quadR_eigen_supportMap hM s g]
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : 0 < hM.eigenvalues i
    · have hnot : i ∉ s := by simp [s, hi]
      have hzero : extendZero s g i = 0 := by simp [extendZero, hnot]
      rw [hzero]
      simp
    · have hle : hM.eigenvalues i ≤ 0 := le_of_not_gt hi
      exact mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
  · change Module.finrank ℂ (LinearMap.range (supportMap (eigU hM) s)) =
      Fintype.card ι - posInertia M hM
    rw [finrank_range_supportMap (eigU_conjTranspose_mul hM) s]
    have hcard : Fintype.card s = Fintype.card ι - posInertia M hM := by
      have h1 : Fintype.card s = (Finset.univ.filter fun i : ι => i ∈ s).card := by
        simpa using (Fintype.card_subtype (fun i : ι => i ∈ s))
      rw [h1]
      have hmem : (Finset.univ.filter fun i : ι => i ∈ s) =
          Finset.univ.filter (fun i : ι => ¬ 0 < hM.eigenvalues i) := by
        ext i; simp [s]
      rw [hmem]
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun i : ι => 0 < hM.eigenvalues i)
      have hpos : (Finset.univ.filter fun i : ι => 0 < hM.eigenvalues i).card =
          posInertia M hM := rfl
      rw [hpos, Finset.card_univ] at hsplit
      omega
    exact hcard

lemma exists_negSubspace_finrank {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    ∃ W : Submodule ℂ (ι → ℂ),
      (∀ v ∈ W, v ≠ 0 → quadR M v < 0) ∧
      Module.finrank ℂ W = negInertia M hM := by
  classical
  let s : Set ι := {i : ι | hM.eigenvalues i < 0}
  let W : Submodule ℂ (ι → ℂ) := LinearMap.range (supportMap (eigU hM) s)
  refine ⟨W, ?_, ?_⟩
  · intro v hv hv0
    obtain ⟨g, rfl⟩ := hv
    have hg0 : g ≠ 0 := by
      intro hg
      apply hv0
      simp [supportMap_apply, hg]
    rw [quadR_eigen_supportMap hM s g]
    apply Finset.sum_neg'
    · intro i _
      by_cases hi : hM.eigenvalues i < 0
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hi) (sq_nonneg _)
      · have hi' : i ∉ s := by simp [s, hi]
        have hzero : extendZero s g i = 0 := by simp [extendZero, hi']
        rw [hzero]
        simp
    · have hnex : ∃ j : s, g j ≠ 0 := by
        by_contra h
        apply hg0
        funext i
        by_contra hi
        exact h ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hnex
      refine ⟨j.1, Finset.mem_univ _, ?_⟩
      have hjmem : j.1 ∈ s := j.2
      have hw : extendZero s g j.1 = g j := by simp [extendZero, hjmem]
      have hlam : hM.eigenvalues j.1 < 0 := hjmem
      have hnorm : 0 < ‖g j‖ ^ 2 := by
        have hpos : 0 < ‖g j‖ := norm_pos_iff.mpr hj
        exact pow_pos hpos 2
      simpa [hw] using mul_neg_of_neg_of_pos hlam hnorm
  · change Module.finrank ℂ (LinearMap.range (supportMap (eigU hM) s)) = negInertia M hM
    rw [finrank_range_supportMap (eigU_conjTranspose_mul hM) s]
    have hnegSub : Fintype.card s = negInertia M hM := by
      have h1 : Fintype.card s = (Finset.univ.filter fun i : ι => i ∈ s).card := by
        simpa using (Fintype.card_subtype (fun i : ι => i ∈ s))
      rw [h1]
      have hmem : (Finset.univ.filter fun i : ι => i ∈ s) =
          Finset.univ.filter (fun i : ι => hM.eigenvalues i < 0) := by
        ext i; simp [s]
      rw [hmem, negInertia]
    exact hnegSub

lemma exists_nonnegSubspace_finrank {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    ∃ Z : Submodule ℂ (ι → ℂ),
      (∀ v ∈ Z, 0 ≤ quadR M v) ∧
      Module.finrank ℂ Z = Fintype.card ι - negInertia M hM := by
  classical
  let s : Set ι := {i : ι | ¬ hM.eigenvalues i < 0}
  let Z : Submodule ℂ (ι → ℂ) := LinearMap.range (supportMap (eigU hM) s)
  refine ⟨Z, ?_, ?_⟩
  · intro v hv
    obtain ⟨g, rfl⟩ := hv
    rw [quadR_eigen_supportMap hM s g]
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : hM.eigenvalues i < 0
    · have hnot : i ∉ s := by simp [s, hi]
      have hzero : extendZero s g i = 0 := by simp [extendZero, hnot]
      rw [hzero]
      simp
    · have hge : 0 ≤ hM.eigenvalues i := le_of_not_gt hi
      exact mul_nonneg hge (sq_nonneg _)
  · change Module.finrank ℂ (LinearMap.range (supportMap (eigU hM) s)) =
      Fintype.card ι - negInertia M hM
    rw [finrank_range_supportMap (eigU_conjTranspose_mul hM) s]
    have hcard : Fintype.card s = Fintype.card ι - negInertia M hM := by
      have h1 : Fintype.card s = (Finset.univ.filter fun i : ι => i ∈ s).card := by
        simpa using (Fintype.card_subtype (fun i : ι => i ∈ s))
      rw [h1]
      have hmem : (Finset.univ.filter fun i : ι => i ∈ s) =
          Finset.univ.filter (fun i : ι => ¬ hM.eigenvalues i < 0) := by
        ext i; simp [s]
      rw [hmem]
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun i : ι => hM.eigenvalues i < 0)
      have hneg : (Finset.univ.filter fun i : ι => hM.eigenvalues i < 0).card =
          negInertia M hM := rfl
      rw [hneg, Finset.card_univ] at hsplit
      omega
    exact hcard

omit [DecidableEq ι] in
lemma finrank_le_of_disjoint_nonpos {M : Matrix ι ι ℂ}
    {W Z : Submodule ℂ (ι → ℂ)} {k : ℕ}
    (hW : ∀ v ∈ W, v ≠ 0 → 0 < quadR M v)
    (hZ : ∀ v ∈ Z, quadR M v ≤ 0)
    (hZrank : Module.finrank ℂ Z = Fintype.card ι - k) :
    Module.finrank ℂ W ≤ k := by
  have hdisj : Disjoint W Z := by
    rw [disjoint_iff_inf_le]
    intro v hv
    rw [Submodule.mem_bot]
    by_contra hv0
    have hpos := hW v hv.1 hv0
    have hnonpos := hZ v hv.2
    linarith
  have hdim := Submodule.finrank_add_finrank_le_of_disjoint hdisj
  rw [hZrank] at hdim
  have htop : Module.finrank ℂ (ι → ℂ) = Fintype.card ι := by simp
  rw [htop] at hdim
  by_cases hk : k ≤ Fintype.card ι
  · omega
  · omega

omit [DecidableEq ι] in
lemma finrank_le_of_disjoint_nonneg {M : Matrix ι ι ℂ}
    {W Z : Submodule ℂ (ι → ℂ)} {k : ℕ}
    (hW : ∀ v ∈ W, v ≠ 0 → quadR M v < 0)
    (hZ : ∀ v ∈ Z, 0 ≤ quadR M v)
    (hZrank : Module.finrank ℂ Z = Fintype.card ι - k) :
    Module.finrank ℂ W ≤ k := by
  have hdisj : Disjoint W Z := by
    rw [disjoint_iff_inf_le]
    intro v hv
    rw [Submodule.mem_bot]
    by_contra hv0
    have hneg := hW v hv.1 hv0
    have hnonneg := hZ v hv.2
    linarith
  have hdim := Submodule.finrank_add_finrank_le_of_disjoint hdisj
  rw [hZrank] at hdim
  have htop : Module.finrank ℂ (ι → ℂ) = Fintype.card ι := by simp
  rw [htop] at hdim
  by_cases hk : k ≤ Fintype.card ι
  · omega
  · omega

lemma posInertia_bound_of_posDefSubspace {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    {W : Submodule ℂ (ι → ℂ)} (hW : ∀ v ∈ W, v ≠ 0 → 0 < quadR M v) :
    Module.finrank ℂ W ≤ posInertia M hM := by
  obtain ⟨Z, hZ, hZrank⟩ := exists_nonposSubspace_finrank hM
  exact finrank_le_of_disjoint_nonpos hW hZ hZrank

lemma negInertia_bound_of_negDefSubspace {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    {W : Submodule ℂ (ι → ℂ)} (hW : ∀ v ∈ W, v ≠ 0 → quadR M v < 0) :
    Module.finrank ℂ W ≤ negInertia M hM := by
  obtain ⟨Z, hZ, hZrank⟩ := exists_nonnegSubspace_finrank hM
  exact finrank_le_of_disjoint_nonneg hW hZ hZrank

end Haynsworth
