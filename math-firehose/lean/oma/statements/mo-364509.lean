import Mathlib

/-!
# Topologically mixing cellular automata on groups

[MathOverflow question 364509](https://mathoverflow.net/questions/364509)
conjectures that a full shift over a finite alphabet of at least two symbols
admits a topologically mixing cellular automaton exactly when the group is
not locally finite. The group indexes the product of discrete alphabet spaces.
Mixing uses the open-set condition on that product, including for uncountable
groups, and both test sets are required to be nonempty.
-/

namespace OMA.S_mo_364509

open Function

def IsTopologicallyMixing {X : Type*} [TopologicalSpace X] (f : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ x ∈ U, (f^[n]) x ∈ V

def shift {G A : Type*} [Group G] (g : G) (x : G → A) : G → A :=
  fun h => x (g⁻¹ * h)

/-- A group admitting a mixing automaton is characterized by the existence
of a finite subset that generates an infinite subgroup. -/
theorem main : ∀ (G A : Type*) [Group G] [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] [Nontrivial A],
    (∃ f : (G → A) → (G → A),
      Continuous f ∧ (∀ (g : G) (x : G → A), f (shift g x) = shift g (f x)) ∧
        IsTopologicallyMixing f) ↔
    ∃ S : Finset G, Infinite (Subgroup.closure (S : Set G)) := by
  sorry

end OMA.S_mo_364509
