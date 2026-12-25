import Mathlib
import Solution.Muirhead.Majorize
import Solution.Muirhead.TTransform
import Solution.Muirhead.TermPair
import Solution.Muirhead.Descent
import Solution.Muirhead.Necessity

open scoped BigOperators

namespace Muirhead

lemma exists_ne_of_not_forall_eq {α : Type*} {z : α → ℝ}
    (h : ¬ ∀ i j, z i = z j) : ∃ i j, z i ≠ z j := by
  by_contra hne
  apply h
  intro i j
  by_contra hij
  exact hne ⟨i, j, hij⟩

lemma sorted_muirhead_le {n : ℕ} (q p z : Fin n → ℝ)
    (hq : Antitone q) (hp : Antitone p)
    (hpre : ∀ m : ℕ, prefixSum q m ≤ prefixSum p m)
    (hsum : ∑ i : Fin n, q i = ∑ i : Fin n, p i)
    (hz : ∀ i, 0 < z i) :
    symmMean z q ≤ symmMean z p := by
  classical
  have main : ∀ d : ℕ, ∀ (q p : Fin n → ℝ), Antitone q → Antitone p →
      (∀ m : ℕ, prefixSum q m ≤ prefixSum p m) →
      (∑ i : Fin n, q i = ∑ i : Fin n, p i) →
      diffCount q p = d → symmMean z q ≤ symmMean z p := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
        intro q p hq hp hpre hsum hdiff
        by_cases hqp : q = p
        · subst hqp
          exact le_rfl
        · obtain ⟨j, k, t, hjk, hpkj, ht0, ht1, hprops⟩ :=
            exists_tTrans_descent hq hp hpre hsum hqp
          obtain ⟨hanti, hpre', hsum', hdiff_lt, _hinter, _hqj, _hpk, _hdisj⟩ := hprops
          let p' := tTrans p j k t
          have hq_le_p' : symmMean z q ≤ symmMean z p' := by
            refine ih (diffCount q p') ?_ q p' hq hanti hpre' hsum' rfl
            rw [← hdiff]
            exact hdiff_lt
          have hp'_le_p : symmMean z p' ≤ symmMean z p :=
            symmMean_tTrans_le (z := z) (p := p) (j := j) (k := k)
              (ne_of_lt hjk) hpkj ht0 ht1 hz
          exact le_trans hq_le_p' hp'_le_p
  exact main (diffCount q p) q p hq hp hpre hsum rfl

lemma sorted_muirhead_eq_iff {n : ℕ} (q p z : Fin n → ℝ)
    (hq : Antitone q) (hp : Antitone p)
    (hpre : ∀ m : ℕ, prefixSum q m ≤ prefixSum p m)
    (hsum : ∑ i : Fin n, q i = ∑ i : Fin n, p i)
    (hz : ∀ i, 0 < z i) :
    (symmMean z q = symmMean z p) ↔ (q = p ∨ ∀ i j, z i = z j) := by
  constructor
  · intro heq
    by_cases hconst : ∀ i j, z i = z j
    · exact Or.inr hconst
    · left
      have hne : ∃ i j, z i ≠ z j := exists_ne_of_not_forall_eq hconst
      by_contra hqp
      obtain ⟨j, k, t, hjk, hpkj, ht0, ht1, hprops⟩ :=
        exists_tTrans_descent hq hp hpre hsum hqp
      obtain ⟨hanti, hpre', hsum', _hdiff, _hinter, _hqj, _hpk, _hdisj⟩ := hprops
      let p' := tTrans p j k t
      have hle_q : symmMean z q ≤ symmMean z p' :=
        sorted_muirhead_le q p' z hq hanti hpre' hsum' hz
      have hlt_p : symmMean z p' < symmMean z p :=
        symmMean_tTrans_lt (z := z) (p := p) (j := j) (k := k)
          (ne_of_lt hjk) hpkj ht0 ht1 hz hne
      linarith
  · rintro (rfl | hconst)
    · rfl
    · by_cases hqp : q = p
      · subst hqp
        rfl
      · have hn : 0 < n := by
          by_contra hn
          have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
          subst hn0
          exact hqp (funext fun i => Fin.elim0 i)
        let i0 : Fin n := ⟨0, hn⟩
        have hconst_fun : z = fun _ : Fin n => z i0 := by
          funext i
          exact hconst i i0
        rw [hconst_fun, symmMean_const q (hz i0), symmMean_const p (hz i0), hsum]

theorem muirhead_full {n : ℕ} (q p : Fin n → ℝ) :
    ((∀ z : Fin n → ℝ, (∀ i, 0 < z i) → symmMean z q ≤ symmMean z p) ↔ Majorizes q p) ∧
    (Majorizes q p → ∀ z : Fin n → ℝ, (∀ i, 0 < z i) →
      (symmMean z q = symmMean z p ↔ PermEq q p ∨ ∀ i j, z i = z j)) := by
  constructor
  · constructor
    · intro h
      exact majorizes_of_symmMean_le h
    · intro hmajor z hz
      rcases hmajor with ⟨σp, σq, hp, hq, hpre, hsum⟩
      have hsum' : (∑ i : Fin n, (q ∘ σq) i) = ∑ i : Fin n, (p ∘ σp) i := by
        have hqsum : (∑ i : Fin n, (q ∘ σq) i) = ∑ i : Fin n, q i := by
          simpa [Function.comp_apply] using Equiv.sum_comp σq q
        have hpsum : (∑ i : Fin n, (p ∘ σp) i) = ∑ i : Fin n, p i := by
          simpa [Function.comp_apply] using Equiv.sum_comp σp p
        rw [hqsum, hpsum, hsum]
      have hpre' : ∀ m : ℕ, prefixSum (q ∘ σq) m ≤ prefixSum (p ∘ σp) m := by
        intro m
        simpa [prefixSum, Function.comp_apply] using hpre m
      have hres := sorted_muirhead_le (q ∘ σq) (p ∘ σp) z hq hp hpre' hsum' hz
      rwa [symmMean_comp_perm z q σq, symmMean_comp_perm z p σp] at hres
  · intro hmajor z hz
    rcases hmajor with ⟨σp, σq, hp, hq, hpre, hsum⟩
    have hsum' : (∑ i : Fin n, (q ∘ σq) i) = ∑ i : Fin n, (p ∘ σp) i := by
      have hqsum : (∑ i : Fin n, (q ∘ σq) i) = ∑ i : Fin n, q i := by
        simpa [Function.comp_apply] using Equiv.sum_comp σq q
      have hpsum : (∑ i : Fin n, (p ∘ σp) i) = ∑ i : Fin n, p i := by
        simpa [Function.comp_apply] using Equiv.sum_comp σp p
      rw [hqsum, hpsum, hsum]
    have hpre' : ∀ m : ℕ, prefixSum (q ∘ σq) m ≤ prefixSum (p ∘ σp) m := by
      intro m
      simpa [prefixSum, Function.comp_apply] using hpre m
    have hres := sorted_muirhead_eq_iff (q ∘ σq) (p ∘ σp) z hq hp hpre' hsum' hz
    rw [symmMean_comp_perm z q σq, symmMean_comp_perm z p σp] at hres
    have hsortEq : ((q ∘ σq) = (p ∘ σp)) ↔ PermEq q p := by
      constructor
      · intro heq_sorted
        exact (permEq_comp_iff q p σq σp).mp
          ((permEq_iff_sorted_eq hq hp).mpr heq_sorted)
      · intro hPerm
        exact (permEq_iff_sorted_eq hq hp).mp
          ((permEq_comp_iff q p σq σp).mpr hPerm)
    rw [hsortEq] at hres
    exact hres

end Muirhead
