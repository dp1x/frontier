import Mathlib

namespace Fuchs

private lemma slope_symm (f : ℝ → ℝ) (a b : ℝ) :
    (f a - f b) / (a - b) = (f b - f a) / (b - a) := by
  by_cases h : a = b
  · rw [h]
  · have h1 : a - b ≠ 0 := sub_ne_zero.mpr h
    have h2 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp [h1, h2] <;> ring

private lemma convex_slope_triple {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {a b c : ℝ} (ha : a ∈ s) (hc : c ∈ s) (hab : a < b) (hbc : b < c) :
    (f b - f a) / (b - a) ≤ (f c - f a) / (c - a) ∧
    (f c - f a) / (c - a) ≤ (f c - f b) / (c - b) := by
  have hca : 0 < c - a := by linarith only [hab, hbc]
  have hba : 0 < b - a := by linarith only [hab]
  have hcb : 0 < c - b := by linarith only [hbc]
  have hw1 : 0 ≤ (c - b) / (c - a) := div_nonneg hcb.le hca.le
  have hw2 : 0 ≤ (b - a) / (c - a) := div_nonneg hba.le hca.le
  have hsum : (c - b) / (c - a) + (b - a) / (c - a) = 1 := by
    field_simp [hca.ne'] <;> ring
  have hcomb : ((c - b) / (c - a)) • a + ((b - a) / (c - a)) • c = b := by
    simp only [smul_eq_mul]
    field_simp [hca.ne'] <;> ring
  have hfb := hf.2 ha hc hw1 hw2 hsum
  rw [hcomb] at hfb
  simp only [smul_eq_mul] at hfb
  have hfb' : (c - a) * f b ≤ (c - b) * f a + (b - a) * f c := by
    have hmul := mul_le_mul_of_nonneg_left hfb hca.le
    have hR : (c - a) * ((c - b) / (c - a) * f a + (b - a) / (c - a) * f c) =
        (c - b) * f a + (b - a) * f c := by
      field_simp [hca.ne'] <;> ring
    linarith only [hmul, hR]
  constructor
  · rw [div_le_div_iff₀ hba hca]; nlinarith only [hfb']
  · rw [div_le_div_iff₀ hca hcb]; nlinarith only [hfb']

private lemma slope_mono_left {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {a b₁ b₂ : ℝ} (ha : a ∈ s) (hb₁ : b₁ ∈ s) (hb₂ : b₂ ∈ s)
    (h₁ : a ≠ b₁) (h₂ : a ≠ b₂) (hb : b₁ ≤ b₂) :
    (f a - f b₁) / (a - b₁) ≤ (f a - f b₂) / (a - b₂) := by
  by_cases heq : b₁ = b₂
  · rw [heq]
  · have hlt : b₁ < b₂ := lt_of_le_of_ne hb heq
    rw [slope_symm f a b₁, slope_symm f a b₂]
    by_cases h1 : a < b₁
    · exact (convex_slope_triple hf ha hb₂ h1 hlt).1
    · have hb1a : b₁ < a := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h₁)
      by_cases h2 : a < b₂
      · rw [slope_symm f b₁ a]
        have ht := convex_slope_triple hf hb₁ hb₂ hb1a h2
        exact ht.1.trans ht.2
      · have hb2a : b₂ < a := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm h₂)
        rw [slope_symm f b₁ a, slope_symm f b₂ a]
        exact (convex_slope_triple hf hb₁ ha hlt hb2a).2

private lemma slope_mono_pair {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s) (hb₁ : b₁ ∈ s) (hb₂ : b₂ ∈ s)
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (f a₁ - f b₁) / (a₁ - b₁) ≤ (f a₂ - f b₂) / (a₂ - b₂) := by
  by_cases hcross : a₁ ≠ b₂
  · calc (f a₁ - f b₁) / (a₁ - b₁)
        ≤ (f a₁ - f b₂) / (a₁ - b₂) := slope_mono_left hf ha₁ hb₁ hb₂ h₁ hcross hb
      _ = (f b₂ - f a₁) / (b₂ - a₁) := slope_symm f a₁ b₂
      _ ≤ (f b₂ - f a₂) / (b₂ - a₂) := slope_mono_left hf hb₂ ha₁ ha₂ (Ne.symm hcross) (Ne.symm h₂) ha
      _ = (f a₂ - f b₂) / (a₂ - b₂) := slope_symm f b₂ a₂
  · have heq : a₁ = b₂ := not_not.mp hcross
    have hb1a : b₁ < a₁ := lt_of_le_of_ne (heq ▸ hb) (Ne.symm h₁)
    have ha1a2 : a₁ < a₂ := lt_of_le_of_ne ha (by intro h; exact h₂ (h.symm.trans heq))
    rw [heq] at h₁ ha₁ hb1a ha1a2 ⊢
    exact (convex_slope_triple hf hb₁ ha₂ hb1a ha1a2).1.trans
      (convex_slope_triple hf hb₁ ha₂ hb1a ha1a2).2

private lemma abel_sum_range (c d : ℕ → ℝ) :
    ∀ m : ℕ, 0 < m →
      ∑ i ∈ Finset.range m, c i * d i =
        (∑ j ∈ Finset.range (m - 1),
          (c j - c (j + 1)) * ∑ i ∈ Finset.range (j + 1), d i) +
        c (m - 1) * ∑ i ∈ Finset.range m, d i
  | 0, hm => absurd hm (lt_irrefl 0)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := abel_sum_range c d (k + 1) (Nat.succ_pos k)
    have h1 : k + 1 - 1 = k := by omega
    have h2 : k + 2 - 1 = k + 1 := by omega
    have hk2 : k + 2 = (k + 1) + 1 := by omega
    rw [h1] at ih
    rw [h2]
    have hL : ∑ i ∈ Finset.range (k + 2), c i * d i =
        ∑ i ∈ Finset.range (k + 1), c i * d i + c (k + 1) * d (k + 1) := by
      rw [hk2, Finset.sum_range_succ]
    have hD : ∑ i ∈ Finset.range (k + 2), d i =
        (∑ i ∈ Finset.range (k + 1), d i) + d (k + 1) := by
      rw [hk2, Finset.sum_range_succ]
    rw [hL, ih, hD]
    rw [Finset.sum_range_succ (f := fun j =>
      (c j - c (j + 1)) * ∑ i ∈ Finset.range (j + 1), d i)]
    ring

theorem fuchs_karamata {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    (p q w : Fin n → ℝ)
    (hp_mem : ∀ i : Fin n, p i ∈ s) (hq_mem : ∀ i : Fin n, q i ∈ s)
    (hp_anti : Antitone p) (hq_anti : Antitone q)
    (hpref : ∀ k : ℕ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i * q i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i * p i)
    (htot : ∑ i : Fin n, w i * q i = ∑ i : Fin n, w i * p i) :
    ∑ i : Fin n, w i * f (q i) ≤ ∑ i : Fin n, w i * f (p i) := by
  classical
  let kept : Finset (Fin n) := Finset.univ.filter fun i : Fin n => p i ≠ q i
  let m : ℕ := kept.card
  by_cases hm0 : m = 0
  · have hemp : kept = ∅ := Finset.card_eq_zero.mp hm0
    have heq : ∀ i : Fin n, p i = q i := fun i => by
      by_contra hne
      have : i ∈ kept := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hemp] at this
      exact (Finset.notMem_empty i) this
    have hsum : ∑ i : Fin n, w i * f (q i) = ∑ i : Fin n, w i * f (p i) :=
      Finset.sum_congr rfl fun i _ => by rw [heq i]
    exact hsum.le
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    let e : Fin m ≃o kept := kept.orderIsoOfFin rfl
    let cNat : ℕ → ℝ := fun t =>
      if h : t < m then
        let i := (e ⟨t, h⟩).1
        (f (p i) - f (q i)) / (p i - q i)
      else 0
    let dNat : ℕ → ℝ := fun t =>
      if h : t < m then
        let i := (e ⟨t, h⟩).1
        w i * (p i - q i)
      else 0
    have hne_kept : ∀ t (h : t < m), p (e ⟨t, h⟩).1 ≠ q (e ⟨t, h⟩).1 :=
      fun t h => (Finset.mem_filter.mp (e ⟨t, h⟩).2).2
    have hsum_cd : ∑ t ∈ Finset.range m, cNat t * dNat t =
        ∑ i : Fin n, w i * (f (p i) - f (q i)) := by
      have h1 : ∑ t ∈ Finset.range m, cNat t * dNat t =
          ∑ t : Fin m, w (e t).1 * (f (p (e t).1) - f (q (e t).1)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [cNat, dNat]
        simp only [t.isLt, dite_true]
        have hsub : p (e t).1 - q (e t).1 ≠ 0 := sub_ne_zero.mpr (hne_kept t.val t.isLt)
        field_simp [hsub] <;> ring
      rw [h1]
      calc ∑ t : Fin m, w (e t).1 * (f (p (e t).1) - f (q (e t).1))
          = ∑ x : kept, w x.1 * (f (p x.1) - f (q x.1)) :=
            Equiv.sum_comp e.toEquiv fun x => w x.1 * (f (p x.1) - f (q x.1))
        _ = ∑ i ∈ kept, w i * (f (p i) - f (q i)) :=
            Finset.sum_coe_sort kept (fun i : Fin n => w i * (f (p i) - f (q i)))
        _ = ∑ i : Fin n, w i * (f (p i) - f (q i)) := by
            refine Finset.sum_subset (Finset.subset_univ kept) fun i _ hni => ?_
            have hpq : p i = q i := by
              by_contra hne
              exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            rw [hpq, sub_self, mul_zero]
    have hsum_d : ∑ t ∈ Finset.range m, dNat t = 0 := by
      have h1 : ∑ t ∈ Finset.range m, dNat t =
          ∑ i : Fin n, w i * (p i - q i) := by
        rw [← Fin.sum_univ_eq_sum_range]
        calc ∑ t : Fin m, dNat t.val
            = ∑ t : Fin m, w (e t).1 * (p (e t).1 - q (e t).1) :=
              Finset.sum_congr rfl fun t _ => by simp only [dNat, t.isLt, dite_true]
          _ = ∑ x : kept, w x.1 * (p x.1 - q x.1) :=
              Equiv.sum_comp e.toEquiv fun x => w x.1 * (p x.1 - q x.1)
          _ = ∑ i ∈ kept, w i * (p i - q i) :=
              Finset.sum_coe_sort kept (fun i : Fin n => w i * (p i - q i))
          _ = ∑ i : Fin n, w i * (p i - q i) := by
              refine Finset.sum_subset (Finset.subset_univ kept) fun i _ hni => ?_
              have hpq : p i = q i := by
                by_contra hne
                exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
              rw [hpq, sub_self, mul_zero]
      rw [h1]
      simp only [mul_sub, Finset.sum_sub_distrib, htot, sub_self]
    have habel := abel_sum_range cNat dNat m hm
    rw [hsum_d, mul_zero, add_zero] at habel
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range (m - 1),
        (cNat j - cNat (j + 1)) * ∑ t ∈ Finset.range (j + 1), dNat t := by
      refine Finset.sum_nonneg fun j hj => ?_
      have hj_lt : j < m - 1 := Finset.mem_range.mp hj
      have hj0 : j < m := by omega
      have hj1 : j + 1 < m := by omega
      have hc : 0 ≤ cNat j - cNat (j + 1) := by
        dsimp only [cNat]
        simp only [hj0, hj1, dite_true]
        have hle : (e ⟨j, hj0⟩).1 ≤ (e ⟨j + 1, hj1⟩).1 :=
          e.monotone (show (⟨j, hj0⟩ : Fin m) ≤ ⟨j + 1, hj1⟩ by exact Nat.le_succ j)
        exact sub_nonneg.mpr (slope_mono_pair hf (hp_mem _) (hp_mem _) (hq_mem _) (hq_mem _)
          (hne_kept (j + 1) hj1) (hne_kept j hj0) (hp_anti hle) (hq_anti hle))
      have hd : 0 ≤ ∑ t ∈ Finset.range (j + 1), dNat t := by
        let cut : ℕ := (e ⟨j, hj0⟩).1.val + 1
        have heq_pref : ∑ t ∈ Finset.range (j + 1), dNat t =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < cut), w i * (p i - q i) := by
          have hL : ∑ t ∈ Finset.range (j + 1), dNat t =
              ∑ i ∈ (Finset.univ.filter fun t : Fin m => t.val < j + 1).image
                (fun t => (e t).1), w i * (p i - q i) := by
            rw [Finset.sum_image (fun a _ b _ hab => e.injective (Subtype.ext hab))]
            rw [Finset.sum_bij (fun t ht =>
              (⟨t, by have hlt : t < j + 1 := Finset.mem_range.mp ht; omega⟩ : Fin m))]
            · intro t ht
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩
            · intro t₁ _ t₂ _ heq
              exact congrArg Fin.val heq
            · intro t ht
              have hlt : t.val < j + 1 := (Finset.mem_filter.mp ht).2
              exact ⟨t.val, Finset.mem_range.mpr hlt, rfl⟩
            · intro t ht
              have htm : t < m := by
                have hlt : t < j + 1 := Finset.mem_range.mp ht
                omega
              simp only [dNat, htm, dite_true]
          rw [hL]
          have hsub : (Finset.univ.filter fun t : Fin m => t.val < j + 1).image
                (fun t => (e t).1) =
              kept.filter (fun i : Fin n => i.val < cut) := by
            ext i
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨t, ht, rfl⟩
              refine ⟨(e t).2, ?_⟩
              have hle : (e t).1 ≤ (e ⟨j, hj0⟩).1 :=
                e.monotone (show t ≤ ⟨j, hj0⟩ by exact Nat.le_of_lt_succ ht)
              exact Nat.lt_succ_of_le hle
            · rintro ⟨hi_kept, hi_lt⟩
              refine ⟨e.symm ⟨i, hi_kept⟩, ?_, by simp⟩
              have hle : (⟨i, hi_kept⟩ : kept) ≤ e ⟨j, hj0⟩ := Nat.le_of_lt_succ hi_lt
              have := e.symm.monotone hle
              simp only [OrderIso.symm_apply_apply] at this
              exact Nat.lt_succ_of_le this
          rw [hsub]
          refine Finset.sum_subset (by intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩) ?_
          intro i hi hni
          have hi_lt : i.val < cut := (Finset.mem_filter.mp hi).2
          have hnot : i ∉ kept := fun hk => hni (Finset.mem_filter.mpr ⟨hk, hi_lt⟩)
          have hpq : p i = q i := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          rw [hpq, sub_self, mul_zero]
        rw [heq_pref]
        have hp_pref := hpref cut
        simp only [mul_sub, Finset.sum_sub_distrib]
        linarith only [hp_pref]
      exact mul_nonneg hc hd
    have hdiff : 0 ≤ ∑ i : Fin n, w i * (f (p i) - f (q i)) := by
      rw [← hsum_cd, habel]; exact hnonneg
    simp only [mul_sub, Finset.sum_sub_distrib] at hdiff
    linarith only [hdiff]

end Fuchs
