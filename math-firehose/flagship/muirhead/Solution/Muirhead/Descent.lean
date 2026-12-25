import Mathlib
import Solution.Muirhead.Majorize
import Solution.Muirhead.TTransform
import Solution.Muirhead.DescentBase
import Solution.Muirhead.DescentSetup
open scoped BigOperators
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
  obtain ⟨D⟩ := exists_descent_setup hq hp hpre hsum hqp
  let j := D.j
  let k := D.k
  let t := D.t
  let ε := D.ε
  let p' := tTrans p j k t
  have hjk_fin : j < k := D.hjk
  have hpj_gt_pk : p k < p j := D.hpk_gt
  have ht0 : 0 < t := D.ht0
  have ht1 : t < 1 := D.ht1
  have hp'j : p' j = p j - ε := D.hpj
  have hp'k : p' k = p k + ε := D.hpk_eq
  have hp'_other : ∀ i : Fin n, i ≠ j → i ≠ k → p' i = p i := by
    intro i hij hik
    change tTrans p j k t i = p i
    exact tTrans_apply_of_ne p t hij hik
  have hinter : ∀ i : Fin n, j < i → i < k → q i = p i := D.hinter
  have hqj_le_p'j : q j ≤ p' j := D.hqj_le
  have hp'k_le_qk : p' k ≤ q k := D.hpk_le
  have hdisj : p' j = q j ∨ p' k = q k := D.hdisj
  have hk_min : ∀ i : Fin n, i.val < k.val → q i ≤ p i := D.hk_min
  have hqj_lt_pj : q j < p j := D.hqj_lt
  have hpk : p k < q k := D.hpk_lt
  have hqk_le_qj : q k ≤ q j := hq (le_of_lt hjk_fin)
  have hε_le_a : ε ≤ p j - q j := by linarith [hqj_le_p'j, hp'j]
  have hε_le_b : ε ≤ q k - p k := by linarith [hp'k_le_qk, hp'k]
  have h2ε : 2 * ε ≤ p j - p k := by linarith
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
      rcases hdisj with hjeq | hkeq
      · refine ⟨j, ?_, ?_⟩
        · rw [mem_diffSet]
          exact ne_of_lt hqj_lt_pj
        · rw [mem_diffSet]
          intro h
          apply h
          exact hjeq.symm
      · refine ⟨k, ?_, ?_⟩
        · rw [mem_diffSet]
          exact (ne_of_lt hpk).symm
        · rw [mem_diffSet]
          intro h
          apply h
          exact hkeq.symm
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
