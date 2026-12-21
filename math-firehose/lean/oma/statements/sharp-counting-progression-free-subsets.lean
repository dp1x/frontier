import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset

/-!
# Sharp counting of progression-free subsets at every interval length

Source: Morris, Ortega and Rué, *Counting subsets of integers free of arithmetic
configurations*, the Cameron–Erdős question discussed in Sections 1 and 7,
https://arxiv.org/html/2607.17746.

Let `I_k(n)` count subsets of `{1, …, n}` without a nonconstant `k`-term
arithmetic progression, and let `r_k(n)` be the maximum size of such a subset.
The question is whether `log₂(I_k(n)) / r_k(n)` tends to `1` as `n` runs
through all positive integers, for each fixed `k ≥ 3`.
-/

namespace OMA.S_sharp_counting_progression_free_subsets

/-- No `k`-term arithmetic progression with positive common difference is contained in `s`. -/
def ProgressionFree (k : ℕ) (s : Finset ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ s

/-- The finite family of progression-free subsets of `{1, …, n}`, including the empty set. -/
noncomputable def freeSubsets (k n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((Finset.range (n + 1)).erase 0).powerset.filter (ProgressionFree k)

/-- The number of progression-free subsets of `{1, …, n}`. -/
noncomputable def count (k n : ℕ) : ℕ := (freeSubsets k n).card

/-- The largest size of a progression-free subset of `{1, …, n}`. -/
noncomputable def maxSize (k n : ℕ) : ℕ := (freeSubsets k n).sup Finset.card

/-- Full-sequence form of the Cameron–Erdős counting question. -/
theorem main : ∀ k : ℕ, 3 ≤ k →
    Filter.Tendsto
      (fun n : ℕ => (Real.log (count k n : ℝ) / Real.log 2) / (maxSize k n : ℝ))
      Filter.atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_sharp_counting_progression_free_subsets
