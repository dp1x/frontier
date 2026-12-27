import Mathlib
import Solution.Popoviciu.Basics
import Solution.Popoviciu.Descent
import Solution.Popoviciu.Hinge

open scoped BigOperators

lemma tTrans_diff_lt {n : ℕ} {q p : Fin n → ℝ} (D : DescentSetup q p) :
    diffCount q (tTrans p D.j D.k D.t) < diffCount q p := by
  classical
  let j := D.j
  let k := D.k
  let t := D.t
  let ε := D.ε
  let p' := tTrans p j k t
  have hjk_fin : j < k := D.hjk
  have hqj_lt_pj : q j < p j := D.hqj_lt
  have hpk : p k < q k := D.hpk_lt
  have hqj_le_p'j : q j ≤ p' j := D.hqj_le
  have hp'k_le_qk : p' k ≤ q k := D.hpk_le
  have hp'j : p' j = p j - ε := D.hpj
  have hp'k : p' k = p k + ε := D.hpk_eq
  have hp'_other : ∀ i : Fin n, i ≠ j → i ≠ k → p' i = p i := by
    intro i hij hik
    exact tTrans_apply_of_ne p t hij hik
  have hdisj : p' j = q j ∨ p' k = q k := D.hdisj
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
        exact h hjeq.symm
    · refine ⟨k, ?_, ?_⟩
      · rw [mem_diffSet]
        exact (ne_of_lt hpk).symm
      · rw [mem_diffSet]
        intro h
        exact h hkeq.symm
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
  change (diffSet q p').card < (diffSet q p).card
  omega

lemma sum_tTrans_le {N : ℕ} {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {p : Fin N → ℝ} (hmem : ∀ i, p i ∈ s)
    {j k : Fin N} (hjk : j ≠ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∀ i, tTrans p j k t i ∈ s) ∧
      (∑ i : Fin N, f (tTrans p j k t i) ≤ ∑ i : Fin N, f (p i)) := by
  classical
  have h1t : 0 ≤ 1 - t := by linarith
  have hconv := convex_iff_add_mem.mp hf.1
  have hmem_j : tTrans p j k t j ∈ s := by
    have h := hconv (hmem j) (hmem k) h1t ht0 (by ring)
    simpa [tTrans_apply_j p hjk t, smul_eq_mul] using h
  have hmem_k : tTrans p j k t k ∈ s := by
    have h := hconv (hmem j) (hmem k) ht0 h1t (by ring)
    simpa [tTrans_apply_k p hjk t, smul_eq_mul] using h
  have hmem_all : ∀ i, tTrans p j k t i ∈ s := by
    intro i
    by_cases hij : i = j
    · subst hij
      exact hmem_j
    · by_cases hik : i = k
      · subst hik
        exact hmem_k
      · rw [tTrans_apply_of_ne p t hij hik]
        exact hmem i
  refine ⟨hmem_all, ?_⟩
  have hj_le : f (tTrans p j k t j) ≤ (1 - t) * f (p j) + t * f (p k) := by
    have h := hf.2 (hmem j) (hmem k) h1t ht0 (by ring)
    simpa [tTrans_apply_j p hjk t, smul_eq_mul] using h
  have hk_le : f (tTrans p j k t k) ≤ t * f (p j) + (1 - t) * f (p k) := by
    have h := hf.2 (hmem j) (hmem k) ht0 h1t (by ring)
    simpa [tTrans_apply_k p hjk t, smul_eq_mul] using h
  have hother : (∑ i ∈ (Finset.univ.erase j).erase k, f (tTrans p j k t i)) =
      ∑ i ∈ (Finset.univ.erase j).erase k, f (p i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [tTrans_apply_of_ne p t hij hik]
  calc ∑ i : Fin N, f (tTrans p j k t i)
      = (∑ i ∈ (Finset.univ.erase j).erase k, f (tTrans p j k t i)) +
          f (tTrans p j k t j) + f (tTrans p j k t k) := sum_split_two _ hjk
    _ ≤ (∑ i ∈ (Finset.univ.erase j).erase k, f (p i)) +
          ((1 - t) * f (p j) + t * f (p k)) +
          (t * f (p j) + (1 - t) * f (p k)) := by
          rw [hother]
          linarith [hj_le, hk_le]
    _ = ∑ i : Fin N, f (p i) := by
          rw [sum_split_two (fun i => f (p i)) hjk]
          ring

lemma karamata_of_sorted {N : ℕ} {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {q p : Fin N → ℝ} (hq : Antitone q) (hp : Antitone p)
    (hpre : ∀ m : ℕ, prefixSum q m ≤ prefixSum p m)
    (hsum : ∑ i : Fin N, q i = ∑ i : Fin N, p i)
    (hmem : ∀ i : Fin N, p i ∈ s) :
    ∑ i : Fin N, f (q i) ≤ ∑ i : Fin N, f (p i) := by
  classical
  have main : ∀ d : ℕ, ∀ (q p : Fin N → ℝ), Antitone q → Antitone p →
      (∀ m : ℕ, prefixSum q m ≤ prefixSum p m) →
      (∑ i : Fin N, q i = ∑ i : Fin N, p i) →
      diffCount q p = d → (∀ i : Fin N, p i ∈ s) →
      ∑ i : Fin N, f (q i) ≤ ∑ i : Fin N, f (p i) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro q p hq hp hpre hsum hdiff hmem
      by_cases hqp : q = p
      · subst hqp
        exact le_rfl
      · obtain ⟨D, hanti, hpre', hsum'⟩ :=
          exists_tTrans_descent_basic hq hp hpre hsum hqp
        let p' := tTrans p D.j D.k D.t
        have hstep := sum_tTrans_le (s := s) (f := f) hf hmem (ne_of_lt D.hjk)
          D.ht0.le D.ht1.le
        have hmem' : ∀ i : Fin N, p' i ∈ s := hstep.1
        have hdiff_lt : diffCount q p' < diffCount q p := tTrans_diff_lt D
        have hle1 : ∑ i : Fin N, f (q i) ≤ ∑ i : Fin N, f (p' i) := by
          refine ih (diffCount q p') ?_ q p' hq hanti hpre' hsum' rfl hmem'
          rw [← hdiff]
          exact hdiff_lt
        exact le_trans hle1 hstep.2
  exact main (diffCount q p) q p hq hp hpre hsum rfl hmem

lemma karamata_general {N : ℕ} {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    (q p : Fin N → ℝ)
    (hhinge : ∀ c : ℝ, ∑ i : Fin N, max (q i - c) 0 ≤
      ∑ i : Fin N, max (p i - c) 0)
    (hsum : ∑ i : Fin N, q i = ∑ i : Fin N, p i)
    (hmem : ∀ i : Fin N, p i ∈ s) :
    ∑ i : Fin N, f (q i) ≤ ∑ i : Fin N, f (p i) := by
  classical
  let σq := Tuple.sortDesc q
  let σp := Tuple.sortDesc p
  let qs : Fin N → ℝ := q ∘ σq
  let ps : Fin N → ℝ := p ∘ σp
  have hqanti : Antitone qs := by
    simpa [qs, σq] using Tuple.antitone_sortDesc q
  have hpanti : Antitone ps := by
    simpa [ps, σp] using Tuple.antitone_sortDesc p
  have hqsum : ∑ i : Fin N, qs i = ∑ i : Fin N, q i := by
    simpa [qs, Function.comp_apply] using Equiv.sum_comp σq q
  have hpsum : ∑ i : Fin N, ps i = ∑ i : Fin N, p i := by
    simpa [ps, Function.comp_apply] using Equiv.sum_comp σp p
  have hsums : ∑ i : Fin N, qs i = ∑ i : Fin N, ps i := by
    rw [hqsum, hpsum, hsum]
  have hpre : ∀ k : ℕ, prefixSum qs k ≤ prefixSum ps k := by
    refine hinge_to_prefix hqanti hpanti hsums ?_
    intro c
    have hqperm : ∑ i : Fin N, max (qs i - c) 0 =
        ∑ i : Fin N, max (q i - c) 0 := by
      have := Equiv.sum_comp σq (fun i : Fin N => max (q i - c) 0)
      simpa [qs, Function.comp_apply] using this
    have hpperm : ∑ i : Fin N, max (ps i - c) 0 =
        ∑ i : Fin N, max (p i - c) 0 := by
      have := Equiv.sum_comp σp (fun i : Fin N => max (p i - c) 0)
      simpa [ps, Function.comp_apply] using this
    rw [hqperm, hpperm]
    exact hhinge c
  have hmem_ps : ∀ i, ps i ∈ s := fun i => hmem (σp i)
  have hmp := karamata_of_sorted hf hqanti hpanti hpre hsums hmem_ps
  have hfq : ∑ i : Fin N, f (qs i) = ∑ i : Fin N, f (q i) := by
    simpa [qs, Function.comp_apply] using Equiv.sum_comp σq (fun i => f (q i))
  have hfp : ∑ i : Fin N, f (ps i) = ∑ i : Fin N, f (p i) := by
    simpa [ps, Function.comp_apply] using Equiv.sum_comp σp (fun i => f (p i))
  rwa [hfq, hfp] at hmp
