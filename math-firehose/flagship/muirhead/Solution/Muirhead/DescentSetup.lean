import Mathlib
import Solution.Muirhead.Majorize
import Solution.Muirhead.TTransform
import Solution.Muirhead.DescentBase

open scoped BigOperators

structure DescentSetup {n : ℕ} (q p : Fin n → ℝ) where
  j : Fin n
  k : Fin n
  t : ℝ
  ε : ℝ
  hjk : j < k
  hpk_gt : p k < p j
  ht0 : 0 < t
  ht1 : t < 1
  hε_pos : 0 < ε
  hpj : tTrans p j k t j = p j - ε
  hpk_eq : tTrans p j k t k = p k + ε
  hinter : ∀ i : Fin n, j < i → i < k → q i = p i
  hqj_le : q j ≤ tTrans p j k t j
  hpk_le : tTrans p j k t k ≤ q k
  hdisj : tTrans p j k t j = q j ∨ tTrans p j k t k = q k
  hk_min : ∀ i : Fin n, i.val < k.val → q i ≤ p i
  hqj_lt : q j < p j
  hpk_lt : p k < q k

lemma exists_descent_setup {n : ℕ} {q p : Fin n → ℝ}
    (hq : Antitone q) (_hp : Antitone p)
    (hpre : ∀ m : ℕ, prefixSum q m ≤ prefixSum p m)
    (hsum : ∑ i : Fin n, q i = ∑ i : Fin n, p i)
    (hqp : q ≠ p) : Nonempty (DescentSetup q p) := by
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
  refine ⟨⟨j, k, t, ε, hjk_fin, hpj_gt_pk, ht0, ht1, hε_pos, hp'j, hp'k, hinter,
    hqj_le_p'j, hp'k_le_qk, hdisj, hk_min, hqj_lt_pj, hpk⟩⟩
