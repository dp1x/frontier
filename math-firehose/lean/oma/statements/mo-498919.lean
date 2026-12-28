import Mathlib

/-!
# A lower bound on the number of involutions in a finite simple group

Source: https://mathoverflow.net/questions/498919
Credit: Groups (MathOverflow question); Alexander J. Malcolm (involution width).
See https://arxiv.org/abs/1611.06900, Theorem 1 and Theorem 2.3.

Every element of a nonabelian finite simple group is a product of at
most four involutions. In a shortest such product, consecutive
involutions are distinct. If there are I involutions, counting these
products gives the lower bound on I expressed by the inequality below.
The same count with three factors applies to alternating groups.
-/

namespace OMA.S_mo_498919

noncomputable def involutions (G : Type) [Group G] : ℕ :=
  Nat.card {g : G // orderOf g = 2}

def wordBound (i d : ℕ) : ℕ :=
  1 + ∑ j ∈ Finset.range d, i * (i - 1) ^ j

theorem main :
    (∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      (∃ x y : G, x * y ≠ y * x) → Nat.card G ≤ wordBound (involutions G) 4) ∧
    (∀ n : ℕ, 5 ≤ n →
      Nat.card (alternatingGroup (Fin n)) ≤ wordBound (involutions (alternatingGroup (Fin n))) 3) := by
  sorry

end OMA.S_mo_498919
