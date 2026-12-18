import FormalConjectures.ErdosProblems.«67»

/- Erdős Problem 67 --- the Erdős discrepancy problem.

Target: `Erdos67.erdos_67`: for every `f : ℕ → {-1, 1}` and every `C > 0` there
are `d ≥ 1` and `m ≥ 1` with `C < |∑ k ∈ Finset.Icc 1 m, f (k * d)|`.

This is Tao's theorem [Ta16].  The candidate proves the easy range `C < 1`
(take `d = m = 1`) and reduces the general case to the discrepancy core: assuming
that all the sums are bounded by `C`, Tao's theorem gives the contradiction.
Mathlib has no formalization of the problem (a Loogle search for discrepancy
returns no declaration), so that last step is left open; this file is an
unverified candidate, not a proof. -/

theorem OMA.solution : type_of% @Erdos67.erdos_67 := by
  intro f C hC
  -- Every value of `f` is `-1` or `1`.
  have hmem : ∀ n : ℕ, (f n).1 ∈ ({-1, 1} : Finset ℝ) := fun n => (f n).2
  have habs : ∀ n : ℕ, |(f n).1| = 1 := by
    intro n
    have h := hmem n
    simp at h
    rcases h with hneg | hpos
    · rw [hneg]; norm_num
    · rw [hpos]; norm_num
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
      -- `h` is the negation of the goal: a uniform discrepancy bound.
      have hb : ∀ d : ℕ, 1 ≤ d → ∀ m : ℕ, 1 ≤ m →
          |∑ k ∈ Finset.Icc 1 m, (f (k * d)).1| ≤ C := by
        intro d hd m hm
        by_contra hlt
        exact h ⟨d, hd, m, hm, not_le.mp hlt⟩
      have h1 := hb 1 le_rfl 1 le_rfl
      rw [Finset.Icc_self, Finset.sum_singleton, mul_one, habs 1] at h1
      -- `h1 : 1 ≤ C`.
      have h2 : |(f 1).1 + (f (1 + 1)).1| ≤ C := by
        have h' := hb 1 le_rfl (1 + 1) (by norm_num)
        rw [Finset.sum_Icc_succ_top (a := 1) (b := 1) (by norm_num), Finset.Icc_self,
          Finset.sum_singleton, mul_one] at h'
        exact h'
      -- Tao's theorem rules out every bounded-discrepancy configuration;
      -- that remaining argument is the open (unformalized) core.
      -- Note that `hb` already contradicts `C < 2`: from `m = 2, 4, 6, 8`
      -- one gets `f (2d) = -f d`, `f (3d) = -f d`, `f (5d) = -f d`,
      -- `f (7d) = f d` for every `d ≥ 1`, and then `m = 10` gives a sum `±2`.
    exact hTao
