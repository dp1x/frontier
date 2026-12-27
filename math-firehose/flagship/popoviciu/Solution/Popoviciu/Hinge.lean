import Mathlib
import Solution.Popoviciu.Basics

open scoped BigOperators

lemma hinge_to_prefix {N : ℕ} {q p : Fin N → ℝ}
    (_hq : Antitone q) (hp : Antitone p)
    (hsum : ∑ i : Fin N, q i = ∑ i : Fin N, p i)
    (hhinge : ∀ c : ℝ, ∑ i : Fin N, max (q i - c) 0 ≤
      ∑ i : Fin N, max (p i - c) 0) :
    ∀ k : ℕ, prefixSum q k ≤ prefixSum p k := by
  intro k
  by_cases hk0 : k = 0
  · subst hk0
    rw [prefixSum_zero, prefixSum_zero]
  · by_cases hkN : N ≤ k
    · rw [prefixSum_full q hkN, prefixSum_full p hkN, hsum]
    · have hklt : k < N := lt_of_not_ge hkN
      classical
      let c : ℝ := p ⟨k, hklt⟩
      let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val < k)
      have hScard : S.card = k := card_filter_val_lt (le_of_lt hklt)
      have hp_max : ∀ i : Fin N, max (p i - c) 0 =
          if i.val < k then p i - c else 0 := by
        intro i
        by_cases hi : i.val < k
        · have hle : c ≤ p i := hp (Fin.le_def.mpr (le_of_lt hi))
          rw [max_eq_left (sub_nonneg.mpr hle)]
          simp [hi]
        · have hge : k ≤ i.val := le_of_not_gt hi
          have hle : p i ≤ c := hp (Fin.le_def.mpr hge)
          rw [max_eq_right (sub_nonpos.mpr hle)]
          simp [hi]
      have hp_sum : ∑ i : Fin N, max (p i - c) 0 = prefixSum p k - (k : ℝ) * c := by
        have hcongr : ∑ i : Fin N, max (p i - c) 0 = ∑ i ∈ S, (p i - c) := by
          have h1 : ∑ i : Fin N, max (p i - c) 0 =
              ∑ i : Fin N, (if i.val < k then p i - c else 0) :=
            Finset.sum_congr rfl fun i _ => hp_max i
          rw [h1]
          simp only [S, Finset.sum_filter]
        have hsub : ∑ i ∈ S, (p i - c) = (∑ i ∈ S, p i) - S.card • c := by
          rw [Finset.sum_sub_distrib, Finset.sum_const]
        have hcardc : S.card • c = (k : ℝ) * c := by
          rw [hScard, nsmul_eq_mul]
        have hSsum : (∑ i ∈ S, p i) = prefixSum p k := rfl
        rw [hcongr, hsub, hcardc, hSsum]
      have hq_sum : ∑ i ∈ S, (q i - c) = prefixSum q k - (k : ℝ) * c := by
        have hsub : ∑ i ∈ S, (q i - c) = (∑ i ∈ S, q i) - S.card • c := by
          rw [Finset.sum_sub_distrib, Finset.sum_const]
        have hcardc : S.card • c = (k : ℝ) * c := by
          rw [hScard, nsmul_eq_mul]
        have hSsum : (∑ i ∈ S, q i) = prefixSum q k := rfl
        rw [hsub, hcardc, hSsum]
      have hq_le_max : ∑ i ∈ S, (q i - c) ≤ ∑ i : Fin N, max (q i - c) 0 := by
        calc ∑ i ∈ S, (q i - c) ≤ ∑ i ∈ S, max (q i - c) 0 :=
              Finset.sum_le_sum fun i _ => le_max_left _ _
          _ ≤ ∑ i : Fin N, max (q i - c) 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                (fun i _ _ => le_max_right _ _)
      have hH := hhinge c
      have hfin : prefixSum q k - (k : ℝ) * c ≤ prefixSum p k - (k : ℝ) * c := by
        calc prefixSum q k - (k : ℝ) * c = ∑ i ∈ S, (q i - c) := hq_sum.symm
          _ ≤ ∑ i : Fin N, max (q i - c) 0 := hq_le_max
          _ ≤ ∑ i : Fin N, max (p i - c) 0 := hH
          _ = prefixSum p k - (k : ℝ) * c := hp_sum
      linarith

lemma hinge_popoviciu {n : ℕ} (hn : 2 ≤ n) (t : Fin n → ℝ) :
    ∑ i : Fin n, max ((∑ j : Fin n, t j) - t i) 0 ≤
      (∑ i : Fin n, max (t i) 0) + ((n : ℝ) - 2) * max (∑ j : Fin n, t j) 0 := by
  classical
  let T : ℝ := ∑ j : Fin n, t j
  let K : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 0 < T - t i)
  have hmax_eq : ∀ i : Fin n, max (T - t i) 0 = if 0 < T - t i then T - t i else 0 := by
    intro i
    by_cases h : 0 < T - t i
    · rw [max_eq_left h.le]
      simp [h]
    · have hle : T - t i ≤ 0 := le_of_not_gt h
      rw [max_eq_right hle]
      simp [h]
  have hsumK : ∑ i : Fin n, max (T - t i) 0 = ∑ i ∈ K, (T - t i) := by
    rw [Finset.sum_congr rfl (fun i _ => hmax_eq i)]
    simp only [K, Finset.sum_filter]
  have hKsum : ∑ i ∈ K, (T - t i) = (K.card : ℝ) * T - ∑ i ∈ K, t i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hTsplit : T = ∑ i ∈ K, t i + ∑ i ∈ Kᶜ, t i := by
    dsimp only [T]
    exact (Finset.sum_add_sum_compl K t).symm
  have hKc_t_le : ∑ i ∈ Kᶜ, t i ≤ ∑ i ∈ Kᶜ, max (t i) 0 :=
    Finset.sum_le_sum fun i _ => le_max_left _ _
  have hbound : ∑ i ∈ K, (T - t i) ≤
      ((K.card : ℝ) - 1) * T + ∑ i ∈ Kᶜ, max (t i) 0 := by
    rw [hKsum, hTsplit]
    ring_nf
    linarith [hKc_t_le]
  have hMc_le_M : ∑ i ∈ Kᶜ, max (t i) 0 ≤ ∑ i : Fin n, max (t i) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Kᶜ)
      (fun i _ _ => le_max_right _ _)
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hKne : K = ∅
  · have hzero : ∑ i : Fin n, max (T - t i) 0 = 0 := by
      rw [hsumK, hKne]
      simp
    rw [hzero]
    have hMnn : 0 ≤ ∑ i : Fin n, max (t i) 0 :=
      Finset.sum_nonneg fun i _ => le_max_right _ _
    have hprod : 0 ≤ ((n : ℝ) - 2) * max T 0 :=
      mul_nonneg (by linarith) (le_max_right _ _)
    linarith
  · have hKpos : 0 < K.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hKne)
    have hk_ge1 : (1 : ℝ) ≤ K.card := by exact_mod_cast hKpos
    have hk_le_n : K.card ≤ n := by
      have h := Finset.card_le_card (Finset.subset_univ K : K ⊆ (Finset.univ : Finset (Fin n)))
      simpa using h
    calc ∑ i : Fin n, max (T - t i) 0 = ∑ i ∈ K, (T - t i) := hsumK
      _ ≤ ((K.card : ℝ) - 1) * T + ∑ i ∈ Kᶜ, max (t i) 0 := hbound
      _ ≤ (∑ i : Fin n, max (t i) 0) + ((n : ℝ) - 2) * max T 0 := by
          by_cases hT : T ≤ 0
          · have h1 : ((K.card : ℝ) - 1) * T ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) hT
            have h2 : 0 ≤ ((n : ℝ) - 2) * max T 0 :=
              mul_nonneg (by linarith) (le_max_right _ _)
            linarith [hMc_le_M]
          · have hTpos : 0 < T := lt_of_not_ge hT
            have hmaxT : max T 0 = T := max_eq_left hTpos.le
            by_cases hkn : K.card = n
            · have hKuniv : K = Finset.univ :=
                Finset.eq_univ_of_card K (by simpa using hkn)
              have hcomp0 : ∑ i ∈ Kᶜ, max (t i) 0 = 0 := by
                simp [hKuniv]
              have hT_le_M : T ≤ ∑ i : Fin n, max (t i) 0 := by
                show (∑ i : Fin n, t i) ≤ ∑ i : Fin n, max (t i) 0
                exact Finset.sum_le_sum fun i _ => le_max_left _ _
              have hkcoef : (K.card : ℝ) - 1 = (n : ℝ) - 1 := by rw [hkn]
              rw [hcomp0, hmaxT, hkcoef]
              have hsplit : ((n : ℝ) - 1) * T = ((n : ℝ) - 2) * T + T := by ring
              rw [hsplit]
              linarith
            · have hk_le_n1 : K.card ≤ n - 1 := by omega
              have hcoef_le : (K.card : ℝ) - 1 ≤ (n : ℝ) - 2 := by
                have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ n)]
                  norm_num
                have h : (K.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk_le_n1
                linarith
              have hmul : ((K.card : ℝ) - 1) * T ≤ ((n : ℝ) - 2) * T :=
                mul_le_mul_of_nonneg_right hcoef_le hTpos.le
              rw [hmaxT]
              linarith [hMc_le_M]
