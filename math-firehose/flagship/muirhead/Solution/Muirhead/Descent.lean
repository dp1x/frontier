import Mathlib
import Solution.Muirhead.Majorize
import Solution.Muirhead.TTransform

open scoped BigOperators

lemma orderEmb_apply_val_ge {K n : ℕ} (e : Fin K ↪o Fin n) (j : Fin K) :
    j.val ≤ (e j).val := by
  rcases K with _ | K
  · exact Fin.elim0 j
  induction j using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ j ih =>
      have hlt_fin : j.castSucc < j.succ := by
        rw [Fin.lt_def]
        change j.val < j.val + 1
        omega
      have hlt : (e j.castSucc).val < (e j.succ).val := e.strictMono hlt_fin
      have ih' : j.val ≤ (e j.castSucc).val := ih
      change j.val + 1 ≤ (e j.succ).val
      omega

lemma card_filter_val_lt {n K : ℕ} (hK : K ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < K)).card = K := by
  classical
  have hPmap : Finset.univ.map (Fin.castLEOrderEmb hK).toEmbedding =
      Finset.univ.filter (fun i : Fin n => i.val < K) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  rw [← hPmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma prefixSum_eq_sum_fin {n : ℕ} (u : Fin n → ℝ) {K : ℕ} (hK : K ≤ n) :
    prefixSum u K = ∑ j : Fin K, u (Fin.castLE hK j) := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < K)
  have hPmap : Finset.univ.map (Fin.castLEOrderEmb hK).toEmbedding = P := by
    ext i
    simp only [P, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  unfold prefixSum
  change (∑ i ∈ P, u i) = ∑ j : Fin K, u (Fin.castLE hK j)
  rw [← hPmap, Finset.sum_map]
  rfl

lemma sum_le_prefix_of_card {n : ℕ} {q : Fin n → ℝ} (hq : Antitone q)
    (T : Finset (Fin n)) {K : ℕ} (hTK : T.card = K) (hK : K ≤ n) :
    (∑ i ∈ T, q i) ≤ prefixSum q K := by
  classical
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · subst hK0
    have hT : T = ∅ := Finset.card_eq_zero.mp hTK
    rw [hT, prefixSum_zero]
    simp
  let eT : Fin K ↪o Fin n := T.orderEmbOfFin hTK
  have hsumT : (∑ i ∈ T, q i) = ∑ j : Fin K, q (eT j) := by
    have hmap : Finset.univ.map eT.toEmbedding = T :=
      Finset.map_orderEmbOfFin_univ T hTK
    rw [← hmap, Finset.sum_map]
    rfl
  rw [hsumT, prefixSum_eq_sum_fin q hK]
  refine Finset.sum_le_sum ?_
  intro j _
  apply hq
  exact Fin.le_def.mpr (orderEmb_apply_val_ge eT j)

lemma card_preimage_filter_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {K : ℕ} (hK : K ≤ n) :
    (Finset.univ.filter (fun i : Fin n => (σ i).val < K)).card = K := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < K)
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (σ i).val < K)
  have hTimg : T.image σ = P := by
    ext j
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hiv : (σ i).val < K := (Finset.mem_filter.mp hi).2
      simp [P, hiv]
    · intro hj
      have hjv : j.val < K := (Finset.mem_filter.mp hj).2
      refine ⟨σ.symm j, ?_, by simp⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using hjv
  have hPcard : P.card = K := by
    dsimp [P]
    exact card_filter_val_lt hK
  have hTcard : T.card = P.card := by
    rw [← hTimg]
    exact (Finset.card_image_of_injective T σ.injective).symm
  exact hTcard.trans hPcard

lemma exists_tTrans_descent {n : ℕ} {q p : Fin n → ℝ}
    (hq : Antitone q) (hp : Antitone p)
    (hpre : ∀ m : ℕ, prefixSum q m ≤ prefixSum p m)
    (hsum : ∑ i : Fin n, q i = ∑ i : Fin n, p i)
    (hqp : q ≠ p) :
    ∃ (j k : Fin n) (t : ℝ),
      j < k ∧ p k < p j ∧ 0 < t ∧ t < 1 ∧
      let p' := tTrans p j k t
      Antitone p' ∧
      (∀ m : ℕ, prefixSum q m ≤ prefixSum p' m) ∧
      (∑ i : Fin n, q i = ∑ i : Fin n, p' i) ∧
      diffCount q p' < diffCount q p ∧
      (∀ i : Fin n, j < i → i < k → q i = p i) ∧
      q j ≤ p' j ∧ p' k ≤ q k ∧
      (p' j = q j ∨ p' k = q k) := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < n, p ⟨m, hm⟩ < q ⟨m, hm⟩ := by
    by_contra hno
    have hle : ∀ i : Fin n, q i ≤ p i := by
      intro i
      by_contra hnot
      exact hno ⟨i.val, i.isLt, lt_of_not_ge hnot⟩
    exact hqp (eq_of_forall_le_of_sum_eq hle hsum)
  let K := Nat.find hex
  obtain ⟨hKn, hpk'⟩ := Nat.find_spec hex
  let k : Fin n := ⟨K, hKn⟩
  have hpk : p k < q k := hpk'
  have hk_min : ∀ i : Fin n, i.val < K → q i ≤ p i := by
    intro i hi
    by_contra hnot
    exact (Nat.find_min hex hi) ⟨i.isLt, lt_of_not_ge hnot⟩
  have hpreK : prefixSum q K ≤ prefixSum p K := hpre K
  have hpreK1 : prefixSum q (K + 1) ≤ prefixSum p (K + 1) := hpre (K + 1)
  rw [prefixSum_succ q hKn, prefixSum_succ p hKn] at hpreK1
  have hDpos : 0 < prefixSum p K - prefixSum q K := by
    have hqpk : 0 < q k - p k := sub_pos.mpr hpk
    have : q k - p k ≤ prefixSum p K - prefixSum q K := by linarith
    linarith
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < K)
  have hDsum : prefixSum p K - prefixSum q K = ∑ i ∈ S, (p i - q i) := by
    unfold prefixSum
    change (∑ i ∈ S, p i) - (∑ i ∈ S, q i) = ∑ i ∈ S, (p i - q i)
    rw [← Finset.sum_sub_distrib]
  have hnonneg : ∀ i ∈ S, 0 ≤ p i - q i := by
    intro i hi
    have hiK : i.val < K := (Finset.mem_filter.mp hi).2
    exact sub_nonneg.mpr (hk_min i hiK)
  have hex_pos : ∃ i ∈ S, 0 < p i - q i := by
    by_contra hno
    have hzero : (∑ i ∈ S, (p i - q i)) = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mpr
      intro i hi
      have hle0 : p i - q i ≤ 0 := le_of_not_gt (fun hpos => hno ⟨i, hi, hpos⟩)
      exact le_antisymm hle0 (hnonneg i hi)
    have hD0 : prefixSum p K - prefixSum q K = 0 := by rw [hDsum, hzero]
    linarith
  let T : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => i.val < K ∧ q i < p i)
  have hTne : T.Nonempty := by
    obtain ⟨i, hiS, hpos⟩ := hex_pos
    refine ⟨i, ?_⟩
    have hiS' : i ∈ S := hiS
    have hivK : i.val < K := (Finset.mem_filter.mp hiS').2
    have hqi : q i < p i := sub_pos.mp hpos
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hivK, hqi⟩
  let j : Fin n := T.max' hTne
  have hjT : j ∈ T := Finset.max'_mem T hTne
  have hjT' : j ∈ T := hjT
  have hj_lt_K : j.val < K := (Finset.mem_filter.mp hjT').2.1
  have hqj_lt_pj : q j < p j := (Finset.mem_filter.mp hjT').2.2
  have hjk_fin : j < k := hj_lt_K
  have hj_max : ∀ i : Fin n, j < i → i.val < K → ¬ q i < p i := by
    intro i hji hiK hlt
    have hiT : i ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hiK, hlt⟩
    have hle : i ≤ j := Finset.le_max' T i hiT
    exact (not_lt_of_ge hle) hji
  have hinter : ∀ i : Fin n, j < i → i < k → q i = p i := by
    intro i hji hik
    have hiK : i.val < K := hik
    have hnot := hj_max i hji hiK
    have hqi_le : q i ≤ p i := hk_min i hiK
    have hpi_le : p i ≤ q i := le_of_not_gt hnot
    exact le_antisymm hqi_le hpi_le
  have hqk_le_qj : q k ≤ q j := hq (le_of_lt hjk_fin)
  have hpj_gt_pk : p k < p j := by linarith
  let a := p j - q j
  let b := q k - p k
  have ha_pos : 0 < a := sub_pos.mpr hqj_lt_pj
  have hb_pos : 0 < b := sub_pos.mpr hpk
  let ε := min a b
  have hε_pos : 0 < ε := lt_min ha_pos hb_pos
  have hε_le_a : ε ≤ a := min_le_left _ _
  have hε_le_b : ε ≤ b := min_le_right _ _
  have h2ε : 2 * ε ≤ p j - p k := by
    have hmin_half : 2 * ε ≤ a + b := by
      rcases le_total a b with hab | hba
      · have hεa : ε = a := min_eq_left hab
        rw [hεa]
        linarith
      · have hεb : ε = b := min_eq_right hba
        rw [hεb]
        linarith
    have hab_le : a + b ≤ p j - p k := by
      dsimp [a, b]
      linarith
    linarith
  have hden_pos : 0 < p j - p k := sub_pos.mpr hpj_gt_pk
  let t := ε / (p j - p k)
  have ht0 : 0 < t := div_pos hε_pos hden_pos
  have ht1 : t < 1 := by
    change ε / (p j - p k) < 1
    rw [div_lt_one hden_pos]
    have h1 : a < p j - p k := by
      dsimp [a]
      have hqj_gt_pk : p k < q j := lt_of_lt_of_le hpk hqk_le_qj
      linarith
    exact lt_of_le_of_lt hε_le_a h1
  let p' := tTrans p j k t
  have hmul : t * (p j - p k) = ε := by
    dsimp [t]
    exact div_mul_cancel₀ ε (ne_of_gt hden_pos)
  have hp'j : p' j = p j - ε := by
    change tTrans p j k t j = p j - ε
    rw [tTrans_apply_j p (ne_of_lt hjk_fin) t]
    nlinarith [hmul]
  have hp'k : p' k = p k + ε := by
    change tTrans p j k t k = p k + ε
    rw [tTrans_apply_k p (ne_of_lt hjk_fin) t]
    nlinarith [hmul]
  have hp'_other : ∀ i : Fin n, i ≠ j → i ≠ k → p' i = p i := by
    intro i hij hik
    change tTrans p j k t i = p i
    exact tTrans_apply_of_ne p t hij hik
  have hqj_le_p'j : q j ≤ p' j := by
    rw [hp'j]
    dsimp [a] at hε_le_a
    linarith
  have hp'k_le_qk : p' k ≤ q k := by
    rw [hp'k]
    dsimp [b] at hε_le_b
    linarith
  have hdisj : p' j = q j ∨ p' k = q k := by
    by_cases hab : a ≤ b
    · left
      have hεa : ε = a := min_eq_left hab
      rw [hp'j, hεa]
      dsimp [a]
      ring
    · right
      have hba : b < a := lt_of_not_ge hab
      have hεb : ε = b := min_eq_right (le_of_lt hba)
      rw [hp'k, hεb]
      dsimp [b]
      ring
  have hleft : ∀ i : Fin n, i < j → p' j ≤ p' i := by
    intro i hij
    have hik : i ≠ k := ne_of_lt (lt_trans hij hjk_fin)
    have hij' : i ≠ j := ne_of_lt hij
    rw [hp'_other i hij' hik, hp'j]
    have hpj_le_pi : p j ≤ p i := hp (le_of_lt hij)
    linarith
  have hmid_j : ∀ i : Fin n, j < i → i < k → p' i ≤ p' j := by
    intro i hji hik
    have hij : i ≠ j := ne_of_gt hji
    have hik' : i ≠ k := ne_of_lt hik
    rw [hp'_other i hij hik', hp'j]
    rw [← hinter i hji hik]
    have hqi_le_qj : q i ≤ q j := hq (le_of_lt hji)
    dsimp [a] at hε_le_a
    linarith
  have hmid_k : ∀ i : Fin n, j < i → i < k → p' k ≤ p' i := by
    intro i hji hik
    have hij : i ≠ j := ne_of_gt hji
    have hik' : i ≠ k := ne_of_lt hik
    rw [hp'_other i hij hik', hp'k]
    rw [← hinter i hji hik]
    have hqk_le_qi : q k ≤ q i := hq (le_of_lt hik)
    dsimp [b] at hε_le_b
    linarith
  have hjk_order : p' k ≤ p' j := by
    rw [hp'j, hp'k]
    linarith [h2ε]
  have hright : ∀ i : Fin n, k < i → p' i ≤ p' k := by
    intro i hki
    have hne_k : i ≠ k := ne_of_gt hki
    have hne_j : i ≠ j := by
      have hji : j < i := lt_trans hjk_fin hki
      exact ne_of_gt hji
    rw [hp'_other i hne_j hne_k, hp'k]
    have hpi_le_pk : p i ≤ p k := hp (le_of_lt hki)
    linarith
  have hanti : Antitone p' := by
    rw [antitone_iff_forall_lt]
    intro a b hab
    by_cases hbj : b ≤ j
    · by_cases hbeq : b = j
      · subst hbeq
        exact hleft a hab
      · have hb_lt_j : b < j := lt_of_le_of_ne hbj hbeq
        have ha_lt_j : a < j := lt_trans hab hb_lt_j
        have hane_j : a ≠ j := ne_of_lt ha_lt_j
        have hane_k : a ≠ k := ne_of_lt (lt_trans ha_lt_j hjk_fin)
        have hbne_j : b ≠ j := ne_of_lt hb_lt_j
        have hbne_k : b ≠ k := ne_of_lt (lt_trans hb_lt_j hjk_fin)
        rw [hp'_other a hane_j hane_k, hp'_other b hbne_j hbne_k]
        exact hp (le_of_lt hab)
    · have hjb : j < b := lt_of_not_ge hbj
      by_cases hbk : b ≤ k
      · by_cases hbeq : b = k
        · subst hbeq
          by_cases haeq : a = j
          · subst haeq
            exact hjk_order
          · by_cases ha_lt_j : a < j
            · exact le_trans hjk_order (hleft a ha_lt_j)
            · have hja : j < a := lt_of_le_of_ne (le_of_not_gt ha_lt_j) (Ne.symm haeq)
              exact hmid_k a hja hab
        · have hb_lt_k : b < k := lt_of_le_of_ne hbk hbeq
          by_cases haeq : a = j
          · subst haeq
            exact hmid_j b hjb hb_lt_k
          · by_cases ha_lt_j : a < j
            · exact le_trans (hmid_j b hjb hb_lt_k) (hleft a ha_lt_j)
            · have hja : j < a := lt_of_le_of_ne (le_of_not_gt ha_lt_j) (Ne.symm haeq)
              have ha_lt_k : a < k := lt_trans hab hb_lt_k
              have hane_j : a ≠ j := ne_of_gt hja
              have hane_k : a ≠ k := ne_of_lt ha_lt_k
              have hbne_j : b ≠ j := ne_of_gt hjb
              have hbne_k : b ≠ k := ne_of_lt hb_lt_k
              rw [hp'_other a hane_j hane_k, hp'_other b hbne_j hbne_k]
              exact hp (le_of_lt hab)
      · have hkb : k < b := lt_of_not_ge hbk
        by_cases ha_before : a < k
        · have hpb : p' b ≤ p' k := hright b hkb
          have hpa : p' k ≤ p' a := by
            by_cases haeq : a = j
            · subst haeq
              exact hjk_order
            · by_cases ha_lt_j : a < j
              · exact le_trans hjk_order (hleft a ha_lt_j)
              · have hja : j < a := lt_of_le_of_ne (le_of_not_gt ha_lt_j) (Ne.symm haeq)
                exact hmid_k a hja ha_before
          exact le_trans hpb hpa
        · by_cases haeq : a = k
          · subst haeq
            exact hright b hkb
          · have hka : k < a := lt_of_le_of_ne (le_of_not_gt ha_before) (Ne.symm haeq)
            have hne_a_j : a ≠ j := by
              have hja : j < a := lt_trans hjk_fin hka
              exact ne_of_gt hja
            have hne_b_j : b ≠ j := by
              have hjb' : j < b := lt_trans hjk_fin hkb
              exact ne_of_gt hjb'
            have hne_a_k : a ≠ k := ne_of_gt hka
            have hne_b_k : b ≠ k := ne_of_gt hkb
            rw [hp'_other a hne_a_j hne_a_k, hp'_other b hne_b_j hne_b_k]
            exact hp (le_of_lt hab)
  have hpre_left : ∀ m : ℕ, m ≤ j.val → prefixSum q m ≤ prefixSum p' m := by
    intro m hm
    have heq : prefixSum p' m = prefixSum p m := by
      unfold prefixSum
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hiv : i.val < m := (Finset.mem_filter.mp hi).2
      have hij : i ≠ j := by
        intro h
        subst h
        omega
      have hik : i ≠ k := by
        intro h
        subst h
        have hjkv : j.val < k.val := hjk_fin
        omega
      exact hp'_other i hij hik
    rw [heq]
    exact hpre m
  have hpre_mid : ∀ m : ℕ, j.val < m → m ≤ k.val →
      prefixSum q m ≤ prefixSum p' m := by
    intro m hjm hmk
    let S := Finset.univ.filter (fun i : Fin n => i.val < m)
    have hjS : j ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hjm
    have hsum_erase : (∑ i ∈ S.erase j, p' i) = ∑ i ∈ S.erase j, p i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
      have hiv : i.val < m := (Finset.mem_filter.mp hiS).2
      have hik : i ≠ k := by
        intro h
        subst h
        omega
      exact hp'_other i hij hik
    have hp'eq : prefixSum p' m = prefixSum p m - ε := by
      have e1 : prefixSum p' m = p' j + ∑ i ∈ S.erase j, p' i := by
        unfold prefixSum
        exact (Finset.add_sum_erase S p' hjS).symm
      have e2 : prefixSum p m = p j + ∑ i ∈ S.erase j, p i := by
        unfold prefixSum
        exact (Finset.add_sum_erase S p hjS).symm
      rw [e1, hsum_erase, e2, hp'j]
      ring
    have hgap_ge : ε ≤ prefixSum p m - prefixSum q m := by
      have hD := prefixSum_sub_eq_sum q p m
      have hnonneg : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m),
          0 ≤ p i - q i := by
        intro i hi
        have hiv : i.val < m := (Finset.mem_filter.mp hi).2
        have hmk' : m ≤ K := hmk
        have hiK : i.val < K := lt_of_lt_of_le hiv hmk'
        exact sub_nonneg.mpr (hk_min i hiK)
      have hjmem : j ∈ Finset.univ.filter (fun i : Fin n => i.val < m) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hjm
      have hle_sum := Finset.single_le_sum (f := fun i => p i - q i) hnonneg hjmem
      have ha_ge : ε ≤ p j - q j := hε_le_a
      rw [hD]
      exact le_trans ha_ge hle_sum
    rw [hp'eq]
    linarith [hpre m]
  have hpre_right : ∀ m : ℕ, k.val < m → prefixSum q m ≤ prefixSum p' m := by
    intro m hkm
    let S := Finset.univ.filter (fun i : Fin n => i.val < m)
    have hjS : j ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hjkv : j.val < k.val := hjk_fin
      omega
    have hkS : k ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hkm
    have hsplitp : prefixSum p m =
        p j + p k + ∑ i ∈ (S.erase j).erase k, p i := by
      unfold prefixSum
      exact sum_eq_sum_add_two S p (ne_of_lt hjk_fin) hjS hkS
    have hsplitp' : prefixSum p' m =
        p' j + p' k + ∑ i ∈ (S.erase j).erase k, p' i := by
      unfold prefixSum
      exact sum_eq_sum_add_two S p' (ne_of_lt hjk_fin) hjS hkS
    have hother : (∑ i ∈ (S.erase j).erase k, p' i) =
        ∑ i ∈ (S.erase j).erase k, p i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      exact hp'_other i hij hik
    have hp'eq : prefixSum p' m = prefixSum p m := by
      rw [hsplitp', hsplitp, hother, hp'j, hp'k]
      ring
    rw [hp'eq]
    exact hpre m
  have hpre' : ∀ m : ℕ, prefixSum q m ≤ prefixSum p' m := by
    intro m
    by_cases h1 : m ≤ j.val
    · exact hpre_left m h1
    · have hjm : j.val < m := lt_of_not_ge h1
      by_cases h2 : m ≤ k.val
      · exact hpre_mid m hjm h2
      · have hkm : k.val < m := lt_of_not_ge h2
        exact hpre_right m hkm
  have hsum' : (∑ i : Fin n, q i) = ∑ i : Fin n, p' i := by
    rw [hsum]
    change (∑ i : Fin n, p i) = ∑ i : Fin n, tTrans p j k t i
    exact (tTrans_sum p (ne_of_lt hjk_fin) t).symm
  have hdiff_lt : diffCount q p' < diffCount q p := by
    have hsub : diffSet q p' ⊆ diffSet q p := by
      intro i hi
      rw [mem_diffSet] at hi ⊢
      by_contra hnot
      have hqi_pi : q i = p i := hnot
      rw [hqi_pi] at hi
      by_cases hij : i = j
      · subst hij
        exact hi (by rw [hp'j]; linarith)
      · by_cases hik : i = k
        · subst hik
          exact hi (by rw [hp'k]; linarith)
        · rw [hp'_other i hij hik] at hi
          exact hi rfl
    have hstrict : ∃ x ∈ diffSet q p, x ∉ diffSet q p' := by
      by_cases hab : a ≤ b
      · have hεa : ε = a := min_eq_left hab
        refine ⟨j, ?_, ?_⟩
        · rw [mem_diffSet]
          exact ne_of_lt hqj_lt_pj
        · rw [mem_diffSet]
          intro h
          apply h
          rw [hp'j, hεa]
          dsimp [a]
          ring
      · have hba : b < a := lt_of_not_ge hab
        have hεb : ε = b := min_eq_right (le_of_lt hba)
        refine ⟨k, ?_, ?_⟩
        · rw [mem_diffSet]
          exact (ne_of_lt hpk).symm
        · rw [mem_diffSet]
          intro h
          apply h
          rw [hp'k, hεb]
          dsimp [b]
          ring
    obtain ⟨x, hxold, hxnew⟩ := hstrict
    have hsub_erase : diffSet q p' ⊆ (diffSet q p).erase x := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_, hsub hy⟩
      intro hyx
      exact hxnew (hyx ▸ hy)
    have hcard_le : (diffSet q p').card ≤ ((diffSet q p).erase x).card :=
      Finset.card_le_card hsub_erase
    have hcard_erase : ((diffSet q p).erase x).card = (diffSet q p).card - 1 :=
      Finset.card_erase_of_mem hxold
    have hpos : 0 < (diffSet q p).card := Finset.card_pos.mpr ⟨x, hxold⟩
    unfold diffCount
    omega
  refine ⟨j, k, t, hjk_fin, hpj_gt_pk, ht0, ht1, ?_⟩
  exact ⟨hanti, hpre', hsum', hdiff_lt, hinter, hqj_le_p'j, hp'k_le_qk, hdisj⟩
