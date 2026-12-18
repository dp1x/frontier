import FormalConjectures.Paper.StrongSensitivityConjecture

-- Problem: Strong Sensitivity Conjecture (bs(f) ≤ s(f)²) — nisanExample sensitivity
-- Upstream: formal-conjectures FormalConjectures/Paper/StrongSensitivityConjecture.lean:136 (declaration StrongSensitivityConjecture.nisanExample_sensitivity)
-- Credit: @salvo-a8
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- UNVERIFIED: no Lean toolchain on the producing host; kernel check happens only in CI.

open Finset StrongSensitivityConjecture

private lemma mem_layer_set {n k : ℕ} :
    ((k : ℚ) ∈ ({(n / 2 : ℚ), (n / 2 : ℚ) + 1} : Finset ℚ)) ↔
      k = n / 2 ∨ k = n / 2 + 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · left
      exact_mod_cast h
    · right
      have h' : (k : ℚ) = ((n / 2 + 1 : ℕ) : ℚ) := by
        push_cast
        exact h
      exact_mod_cast h'
  · rintro (h | h)
    · left
      rw [h]
    · right
      rw [h]
      push_cast
      ring

private lemma card_flip_singleton {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (#{j | flip x {i} j}) =
      if x i = true then #{j | x j} - 1 else #{j | x j} + 1 := by
  have hfilter : (univ.filter fun j => flip x {i} j) =
      if x i = true then (univ.filter fun j => x j).erase i
      else insert i (univ.filter fun j => x j) := by
    ext j
    by_cases hji : j = i
    · subst hji
      cases h : x i <;> simp [flip, h]
    · by_cases hxi : x i = true <;> simp [flip, hji, hxi]
  rw [hfilter]
  by_cases hxi : x i = true
  · rw [if_pos hxi, if_pos hxi, card_erase_of_mem]
    simp [hxi]
  · rw [if_neg hxi, if_neg hxi, card_insert_of_notMem]
    simp [hxi]

private lemma card_add_card_not {n : ℕ} (x : Fin n → Bool) :
    (#{j | x j}) + #{j | ¬ x j} = n := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (p := fun j => (x j : Prop))
  simpa using h

private lemma decide_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · have hq : q := h.mp hp
    simp [hp, hq]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

private lemma sensitive_weight {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    nisanExample n (flip x {i}) ≠ nisanExample n x →
      (x i = true ∧ (#{j | x j} = n / 2 ∨ #{j | x j} = n / 2 + 2)) ∨
      (x i = false ∧ (#{j | x j} = n / 2 - 1 ∨ #{j | x j} = n / 2 + 1)) := by
  intro h
  have hflip := card_flip_singleton x i
  have hne : ¬((#{j | x j} = n / 2 ∨ #{j | x j} = n / 2 + 1) ↔
      (#{j | flip x {i} j} = n / 2 ∨ #{j | flip x {i} j} = n / 2 + 1)) := by
    intro hiff
    apply h
    show decide ((#{j | flip x {i} j} : ℚ) ∈
        ({(n / 2 : ℚ), (n / 2 : ℚ) + 1} : Finset ℚ)) =
      decide ((#{j | x j} : ℚ) ∈ ({(n / 2 : ℚ), (n / 2 : ℚ) + 1} : Finset ℚ))
    exact (decide_congr (by rwa [mem_layer_set, mem_layer_set])).symm
  have hcases :
      ((#{j | x j} = n / 2 ∨ #{j | x j} = n / 2 + 1) ∧
        ¬(#{j | flip x {i} j} = n / 2 ∨ #{j | flip x {i} j} = n / 2 + 1)) ∨
      (¬(#{j | x j} = n / 2 ∨ #{j | x j} = n / 2 + 1) ∧
        (#{j | flip x {i} j} = n / 2 ∨ #{j | flip x {i} j} = n / 2 + 1)) := by
    by_cases hA : (#{j | x j} = n / 2 ∨ #{j | x j} = n / 2 + 1) <;>
      by_cases hB : (#{j | flip x {i} j} = n / 2 ∨ #{j | flip x {i} j} = n / 2 + 1) <;>
      simp_all
  by_cases hxi : x i = true
  · left
    refine ⟨hxi, ?_⟩
    rw [if_pos hxi] at hflip
    rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rcases hA with hA | hA
      · left
        exact hA
      · exfalso
        apply hB
        left
        omega
    · rcases hB with hB | hB
      · exfalso
        apply hA
        right
        omega
      · right
        omega
  · right
    have hxi' : x i = false := by cases h : x i <;> simp_all
    refine ⟨hxi', ?_⟩
    rw [if_neg hxi] at hflip
    rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rcases hA with hA | hA
      · exfalso
        apply hB
        right
        omega
      · right
        exact hA
    · rcases hB with hB | hB
      · left
        omega
      · exfalso
        apply hA
        left
        omega

private lemma sensitivityAt_le_ones {n : ℕ} (x : Fin n → Bool)
    (h : ∀ i, nisanExample n (flip x {i}) ≠ nisanExample n x → x i = true) :
    sensitivityAt (nisanExample n) x ≤ #{j | x j} := by
  unfold sensitivityAt
  exact card_le_card (by
    intro i
    simp only [mem_filter, mem_univ, true_and]
    exact h i)

private lemma sensitivityAt_le_not_ones {n : ℕ} (x : Fin n → Bool)
    (h : ∀ i, nisanExample n (flip x {i}) ≠ nisanExample n x → x i = false) :
    sensitivityAt (nisanExample n) x ≤ #{j | ¬ x j} := by
  unfold sensitivityAt
  exact card_le_card (by
    intro i
    simp only [mem_filter, mem_univ, true_and]
    exact h i)

private lemma sensitivityAt_eq_zero {n : ℕ} (x : Fin n → Bool)
    (h : ∀ i, ¬(nisanExample n (flip x {i}) ≠ nisanExample n x)) :
    sensitivityAt (nisanExample n) x = 0 := by
  unfold sensitivityAt
  have hempty :
      (univ.filter fun i => nisanExample n (flip x {i}) ≠ nisanExample n x) = ∅ := by
    rw [Finset.eq_empty_iff_forall_not_mem]
    intro i
    simp only [mem_filter, mem_univ, true_and]
    exact h i
  rw [hempty]
  simp

theorem OMA.solution : type_of% @StrongSensitivityConjecture.nisanExample_sensitivity := by
  intro n hn hn_pos
  have hn4 : 4 ≤ n := Nat.le_of_dvd hn_pos hn
  have hn2 : n / 2 * 2 = n := Nat.div_mul_cancel (dvd_trans (by norm_num : 2 ∣ 4) hn)
  have hm2 : 2 ≤ n / 2 := by omega
  have hle : ∀ x : Fin n → Bool, sensitivityAt (nisanExample n) x ≤ n / 2 + 2 := by
    intro x
    have hwz : #{j | x j} + #{j | ¬ x j} = n := card_add_card_not x
    by_cases h1 : #{j | x j} = n / 2
    · have hb := sensitivityAt_le_ones x (by
        intro i hi
        rcases sensitive_weight x i hi with ⟨hxi, _⟩ | ⟨_, hw⟩
        · exact hxi
        · exfalso
          rw [h1] at hw
          omega)
      omega
    · by_cases h2 : #{j | x j} = n / 2 + 2
      · have hb := sensitivityAt_le_ones x (by
          intro i hi
          rcases sensitive_weight x i hi with ⟨hxi, _⟩ | ⟨_, hw⟩
          · exact hxi
          · exfalso
            rw [h2] at hw
            omega)
        omega
      · by_cases h3 : #{j | x j} = n / 2 - 1
        · have hb := sensitivityAt_le_not_ones x (by
            intro i hi
            rcases sensitive_weight x i hi with ⟨_, hw⟩ | ⟨hxi, _⟩
            · exfalso
              rw [h3] at hw
              omega
            · exact hxi)
          omega
        · by_cases h4 : #{j | x j} = n / 2 + 1
          · have hb := sensitivityAt_le_not_ones x (by
              intro i hi
              rcases sensitive_weight x i hi with ⟨_, hw⟩ | ⟨hxi, _⟩
              · exfalso
                rw [h4] at hw
                omega
              · exact hxi)
            omega
          · have hz := sensitivityAt_eq_zero x (by
              intro i hi
              rcases sensitive_weight x i hi with ⟨_, hw⟩ | ⟨_, hw⟩
              · rcases hw with hw | hw
                · exact h1 hw
                · exact h2 hw
              · rcases hw with hw | hw
                · exact h3 hw
                · exact h4 hw)
            omega
  have hex : ∃ x : Fin n → Bool, sensitivityAt (nisanExample n) x = n / 2 + 2 := by
    have hm2n : n / 2 + 2 ≤ n := by omega
    obtain ⟨s, _, hsc⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (k := n / 2 + 2) (by simpa using hm2n)
    refine ⟨fun i => decide (i ∈ s), ?_⟩
    have hxw : #{j | (fun i => decide (i ∈ s)) j} = n / 2 + 2 := by
      have hfilter : (univ.filter fun j => (fun i => decide (i ∈ s)) j) = s := by
        ext j
        simp
      rw [hfilter, hsc]
    have hxfalse : nisanExample n (fun i => decide (i ∈ s)) = false := by
      have hmem : ¬(((#{j | (fun i => decide (i ∈ s)) j} : ℚ) ∈
          ({(n / 2 : ℚ), (n / 2 : ℚ) + 1} : Finset ℚ)) := by
        rw [mem_layer_set]
        omega
      unfold nisanExample
      by_cases hp : ((#{j | (fun i => decide (i ∈ s)) j} : ℚ) ∈
          ({(n / 2 : ℚ), (n / 2 : ℚ) + 1} : Finset ℚ))
      · exact absurd hp hmem
      · simp [hp]
    have hxone : ∀ i ∈ s,
        nisanExample n (flip (fun i => decide (i ∈ s)) {i}) = true := by
      intro i hi
      have hxi : (fun i => decide (i ∈ s)) i = true := by simp [hi]
      have hflip := card_flip_singleton (fun i => decide (i ∈ s)) i
      rw [if_pos hxi] at hflip
      have hw' : #{j | flip (fun i => decide (i ∈ s)) {i} j} = n / 2 + 1 := by
        rw [hflip, hxw]
        omega
      have hmem : ((#{j | flip (fun i => decide (i ∈ s)) {i} j} : ℚ) ∈
          ({(n / 2 : ℚ), (n / 2 : ℚ) + 1} : Finset ℚ)) := by
        rw [mem_layer_set]
        right
        exact hw'
      unfold nisanExample
      by_cases hp : ((#{j | flip (fun i => decide (i ∈ s)) {i} j} : ℚ) ∈
          ({(n / 2 : ℚ), (n / 2 : ℚ) + 1} : Finset ℚ))
      · simp [hp]
      · exact absurd hmem hp
    have hset : (univ.filter fun i =>
        nisanExample n (flip (fun i => decide (i ∈ s)) {i}) ≠
        nisanExample n (fun i => decide (i ∈ s))) = s := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hi
        rcases sensitive_weight (fun i => decide (i ∈ s)) i hi with ⟨hxi, _⟩ | ⟨hxi, hw⟩
        · simpa using hxi
        · exfalso
          rw [hxw] at hw
          omega
      · intro hi
        have h1 := hxone i hi
        have h0 := hxfalse
        simp [h1, h0]
    unfold sensitivityAt
    rw [hset, hsc]
  have hsup : sensitivity (nisanExample n) = n / 2 + 2 := by
    apply le_antisymm
    · unfold sensitivity
      apply Finset.sup_le
      intro x _
      exact hle x
    · obtain ⟨x, hx⟩ := hex
      unfold sensitivity
      calc n / 2 + 2 = sensitivityAt (nisanExample n) x := hx.symm
        _ ≤ (univ : Finset (Fin n → Bool)).sup (sensitivityAt (nisanExample n)) :=
            Finset.le_sup (mem_univ x)
  exact hsup
