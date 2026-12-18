import FormalConjectures.ErdosProblems.«424»

/-
# Erdős Problem 424: exact density of the Hofstadter set

Target: `Erdos424.erdos_424.variants.exact_density : generatedSet.HasPosDensity`.

Round-1 error: the candidate referenced
`Erdos424.erdos_424.variants.density_two_thirds`, which does not exist in the
pinned formal-conjectures revision used by this project (it appears only in a
newer revision, where it is still `sorry`). That reference is removed.

This file proves what is elementary about `generatedSet`: it contains `2` and
`3`, and it is closed under `x * y - 1` for distinct inputs. The target itself
is then reduced to the exact-density statement, which is the open mathematical
core: the pinned snapshot declares it `research open`, and no proof of it is
available to this project. The final goal is left unsolved rather than faked.
-/

namespace OMA

namespace Erdos424Attempt

open Erdos424 Set

lemma mem_two : 2 ∈ generatedSet := by
  change 2 ∈ ⋃ n : ℕ, sequenceSet n
  rw [Set.mem_iUnion]
  exact ⟨0, by simp [sequenceSet]⟩

lemma mem_three : 3 ∈ generatedSet := by
  change 3 ∈ ⋃ n : ℕ, sequenceSet n
  rw [Set.mem_iUnion]
  exact ⟨0, by simp [sequenceSet]⟩

lemma sequenceSet_subset_succ (n : ℕ) : sequenceSet n ⊆ sequenceSet (n + 1) := by
  intro x hx
  exact Set.mem_union_left _ hx

lemma sequenceSet_mono : Monotone sequenceSet := by
  intro m n hmn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact subset_rfl
  | succ k ih => exact ih.trans (sequenceSet_subset_succ (m + k))

lemma mul_sub_one_mem {x y : ℕ} (hx : x ∈ generatedSet) (hy : y ∈ generatedSet)
    (hxy : x ≠ y) : x * y - 1 ∈ generatedSet := by
  change x ∈ ⋃ n : ℕ, sequenceSet n at hx
  change y ∈ ⋃ n : ℕ, sequenceSet n at hy
  change x * y - 1 ∈ ⋃ n : ℕ, sequenceSet n
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  refine ⟨max m n + 1, ?_⟩
  have hm' : x ∈ sequenceSet (max m n) := sequenceSet_mono (le_max_left m n) hm
  have hn' : y ∈ sequenceSet (max m n) := sequenceSet_mono (le_max_right m n) hn
  exact Set.mem_union_right _ ⟨x, y, hm', hn', hxy, rfl⟩

end Erdos424Attempt

theorem solution : type_of% @Erdos424.erdos_424.variants.exact_density := by
  show ∃ α : ℝ, α > 0 ∧ generatedSet.HasDensity α
  refine ⟨2 / 3, by norm_num, ?_⟩
  -- OPEN CORE: `generatedSet.HasDensity (2 / 3)`, i.e. almost every `n` with
  -- `n % 3 ≠ 1` belongs to `generatedSet` (the upper bound `2 / 3` is easy
  -- because no element is congruent to `1` modulo `3`). No proof of the lower
  -- bound exists in the pinned formal-conjectures snapshot.

end OMA
