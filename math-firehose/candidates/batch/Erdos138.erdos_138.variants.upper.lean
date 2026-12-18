import FormalConjectures.ErdosProblems.«138»

/-
Phase 9 salvo candidate for `Erdos138.erdos_138.variants.upper` (round 2).

Target: Gowers' 2001 quantitative van der Waerden bound for two colours,
`W k ≤ 2 ^ (2 ^ (2 ^ 2 ^ 2 ^ (k + 9)))`, where
`W k = monoAPNumber 2 k = sInf (monoAP_guarantee_set 2 k)`.

Status: unverified candidate. The cases `k = 0` and `k = 1` are proved.
The remaining case `k ≥ 2` is exactly Gowers' theorem: Mathlib has
Hales-Jewett (`Combinatorics.Line.exists_mono_in_high_dimension`) but no
van der Waerden or Szemeredi upper bound, and the pinned
formal-conjectures closure has no proof of the statement. That case is
left open honestly rather than faked.
-/

open Erdos138

namespace OMA

/-- `1 ≤ 2 ^ n`. -/
lemma one_le_two_pow (n : ℕ) : 1 ≤ 2 ^ n :=
  Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (pow_pos (by norm_num) n))

/-- For `k = 0` every `N` is in the guarantee set: the empty set is a
monochromatic arithmetic progression of length zero. -/
lemma mem_guarantee_zero (N : ℕ) : N ∈ monoAP_guarantee_set 2 0 := by
  intro coloring
  exact ⟨0, ∅, by simp, by simp⟩

/-- For `k = 1` every `N ≥ 1` is in the guarantee set: a singleton is a
monochromatic arithmetic progression of length one. -/
lemma mem_guarantee_one (N : ℕ) (hN : 1 ≤ N) : N ∈ monoAP_guarantee_set 2 1 := by
  intro coloring
  let m : Finset.Icc 1 N := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  refine ⟨coloring m, {m}, ?_, ?_⟩
  · exact Set.IsAPOfLength.one.mpr ⟨1, by simp [m]⟩
  · intro x hx
    exact congrArg coloring (Set.mem_singleton_iff.mp hx)

theorem solution : type_of% @Erdos138.erdos_138.variants.upper := by
  intro k
  suffices h : 2 ^ (2 ^ (2 ^ 2 ^ 2 ^ (k + 9))) ∈ monoAP_guarantee_set 2 k by
    exact Nat.sInf_le h
  rcases k with _ | k
  · exact mem_guarantee_zero _
  rcases k with _ | k
  · exact mem_guarantee_one _ (one_le_two_pow _)
  · intro coloring

end OMA
