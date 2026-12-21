import Mathlib

/-!
# The normalizer of a subgroup

Source: https://mathoverflow.net/questions/262506
Credit: @vince-gonzalez

The post asks about normalizers of infinite cyclic subgroups inside Hilbert modular groups attached
to a totally real number field.

Formalized here is the notion the question is built on, for an arbitrary group: a subgroup is
contained in its own normalizer, and an element lies in the normalizer exactly when conjugation by
it maps the subgroup onto itself.

NOT captured: Hilbert modular groups, the totally real field and its embeddings, infinite cyclic
subgroups, and the description of their normalizers the post is asking for.
-/

namespace OMA.S_mo_262506

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G),
    H ≤ Subgroup.normalizer H ∧
      ∀ g : G, g ∈ Subgroup.normalizer H ↔ ∀ h : G, h ∈ H ↔ g * h * g⁻¹ ∈ H := by
  sorry

end OMA.S_mo_262506
