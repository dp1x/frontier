import Mathlib

/-!
# The stabilizer of a point under a group action

Source: https://mathoverflow.net/questions/375533
Credit: @vince-gonzalez

The post asks how to compute the stabilizer of a fixed vector in the carrier space of an
irreducible representation of a compact Lie group.

Formalized here is the definition that computation starts from, for an arbitrary group acting on an
arbitrary set: an element lies in the stabilizer of a point exactly when it fixes that point, and the
identity always does. This is what makes the stabilizer a subgroup, which is the object the post
wants to identify.

NOT captured: compact Lie groups, irreducible representations, the carrier vector space, and the
explicit description of the stabilizer the post is asking for.
-/

namespace OMA.S_mo_375533

theorem main : ∀ (G : Type) [Group G] (α : Type) [MulAction G α] (x : α) (g : G),
    (g ∈ MulAction.stabilizer G x ↔ g • x = x) ∧ (1 : G) ∈ MulAction.stabilizer G x := by
  sorry

end OMA.S_mo_375533
