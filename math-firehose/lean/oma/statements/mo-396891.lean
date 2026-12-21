import Mathlib

/-!
# Uncountable homogeneous rectangles for subsets of ω₂ × ω₂

Source: https://mathoverflow.net/questions/396891
Credit: @Rekkonnect

The source fixes `C ⊆ ω₂ × ω₂` and asks: must there be uncountable sets `A, B ⊆ ω₂` such that
either `A × B ⊆ C` or `(A × B) ∩ C = ∅`?  This file states that question for an arbitrary type
`X` of cardinality `ℵ₂` (which is the same data as `ω₂` up to a bijection) and for the
homogeneous-rectangle predicate used in the answers to the question.

The source notes that the background theory is at least ZFC and possibly ZFC + MA + ¬CH; the
statement below is the ZFC proposition it asks about.
-/

namespace OMA.S_mo_396891

open Set Cardinal

universe u

/-- A rectangle `A × B` is homogeneous for the colouring `C` when it is either contained in
`C` or disjoint from `C`. -/
def Homogeneous {α β : Type*} (C : Set (α × β)) (A : Set α) (B : Set β) : Prop :=
  A ×ˢ B ⊆ C ∨ Disjoint (A ×ˢ B) C

/-- The question of the source: for every `C ⊆ X × X` with `#X = ℵ₂`, there are uncountable
`A, B ⊆ X` whose rectangle is homogeneous for `C`. -/
theorem main :
    ∀ (X : Type u), Cardinal.mk X = Cardinal.aleph 2 →
      ∀ C : Set (X × X),
        ∃ A B : Set X, ¬ A.Countable ∧ ¬ B.Countable ∧ Homogeneous C A B := by
  sorry

end OMA.S_mo_396891
