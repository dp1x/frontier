import FormalConjectures.ErdosProblems.«67»

/-!
# Erdős Problem 67 --- the Erdős discrepancy problem

Target: `Erdos67.erdos_67`: for every `f : ℕ → {-1, 1}` and every `C > 0` there are
`d ≥ 1` and `m ≥ 1` with `C < |∑ k ∈ Finset.Icc 1 m, f (k * d)|`.

This is Tao's theorem [Ta16].  The candidate proves the easy range `C < 1`
(take `d = m = 1`) and then reduces the general case to the discrepancy core: the
assumption that all the sums are bounded by `C`, which Tao proved impossible.
Mathlib contains no formalization of the problem (a Loogle search for discrepancy
returns no declaration), so the last step is left open; this file is an unverified
candidate, not a proof.
-/

theorem OMA.solution : type_of% @Erdos67.erdos_67 := by
  intro f C hC
  -- Every value of `f` is `-1` or `1`.
  have hmem : ∀ n : ℕ, (f n).1 ∈ ({-1, 1} : Finset ℝ) := fun n => (f n).2
  have habs : ∀ n : ℕ, |(f n).1| = 1 := by
    intro n
    have h := hmem n
    simp at h
    rcases h with h | h <;> rw [h] <;> norm_num
  by_cases hC1 : C < 1
  · -- Easy range: `m = 1` and `d = 1`.
    refine ⟨1, le_rfl, 1, le_rfl, ?_⟩
    have h1 : |∑ k ∈ Finset.Icc 1 1, (f (k * 1)).1| = 1 := by
      rw [Finset.Icc_self, Finset.sum_singleton, mul_one, habs 1]
    rw [h1]
    exact hC1
  · -- General case: the Erdős discrepancy theorem of Tao [Ta16].
    have hTao : ∃ d ≥ 1, ∃ m ≥ 1, C < |∑ k ∈ Finset.Icc 1 m, (f (k * d)).1| := by
      by_contra h
      push_neg at h
      -- `h : ∀ d ≥ 1, ∀ m ≥ 1, |∑ k ∈ Finset.Icc 1 m, (f (k * d)).1| ≤ C`
      -- is a uniform discrepancy bound; Tao proved that no such bound exists.
      have h1 := h 1 le_rfl 1 le_rfl
      rw [Finset.Icc_self, Finset.sum_singleton, mul_one, habs 1] at h1
      -- `h1 : 1 ≤ C`.  The remaining (deep) argument eliminates this case.
    exact hTao
