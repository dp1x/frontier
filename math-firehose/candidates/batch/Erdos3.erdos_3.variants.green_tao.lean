import FormalConjectures.ErdosProblems.«3»

/-!
# Phase 9 salvo candidate: `Erdos3.erdos_3.variants.green_tao` (unverified)

The target is `∃ c > 0, (fun N => r 4 N) ≪ fun N => N * (Real.log N) ^ (-c)`,
the Green-Tao bound for `r 4`. Here `Erdos3.r k N` is
`Set.IsAPOfLengthFree.maxCard k N`, the largest size of a subset of
`{1, ..., N}` containing no non-trivial `k`-term arithmetic progression.

The whole content is the Green-Tao theorem [GrTa17]; neither Mathlib nor the
pinned formal-conjectures tree proves it. The sibling declarations of the same
file are unfinished upstream placeholders as well: `gowers` gives only
`N * (log log N) ^ (-c)`, and `leng_sah_sawhney` gives
`N * exp (-(log log N) ^ c)` for `k ≥ 5` with an unspecified positive `c`.
For `c < 1` the latter is weaker than every polylog bound, so it does not
formally imply the target. Reusing `green_tao` itself would be circular and
would pull the upstream placeholder into the audit.

No Lean toolchain is available on the producing host: this file has NOT been
compiled. The elementary bound below is written out; the candidate stops
exactly at the Green-Tao inequality.
-/

namespace OMA

/-- Trivial upper bound: a subset of `{1, ..., N}` has at most `N` elements,
hence `r k N ≤ N`. -/
theorem maxCard_le (k N : ℕ) : Set.IsAPOfLengthFree.maxCard k N ≤ N := by
  apply csSup_le
  · refine ⟨0, ?_⟩
    refine ⟨∅, Finset.empty_subset _, ?_, by simp⟩
    intro t ht h
    have ht₁ : t ⊆ (∅ : Set ℕ) := by simpa using ht
    have ht₂ : t = ∅ := Set.subset_empty_iff.mp ht₁
    rw [ht₂] at h
    have h0 : (∅ : Set ℕ).IsAPOfLength (0 : ℕ∞) := Set.IsAPOfLength.zero.2 rfl
    rw [h.congr h0]
    simp
  · rintro m ⟨S, hS, -, rfl⟩
    calc S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
      _ = N := by rw [Nat.card_Icc]; simp

theorem solution : type_of% @Erdos3.erdos_3.variants.green_tao := by
  -- The remaining goal is exactly the Green-Tao theorem [GrTa17]:
  -- `r 4 N` is `O(N * (log N) ^ (-c))` for some `c > 0`.
  skip

end OMA
