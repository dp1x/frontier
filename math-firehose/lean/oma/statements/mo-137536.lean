import Mathlib

/-!
# The torsion subgroup is the elements of finite order

Source: https://mathoverflow.net/questions/137536
Credit: @vince-gonzalez

The post asks what is known about the torsion subgroup of the Whitehead group `Wh(π)` of a finite
group of odd order, and in particular whether its 2-primary part is always trivial.

Formalized here is what that subgroup is: for an abelian group, membership in the torsion subgroup
is exactly having finite order. `Wh(π)` is a finitely generated abelian group, so the object the
post asks about is this one, and every question about its primary parts is a question about the
orders of its elements.

NOT captured: Whitehead groups, K-theory, the group `π` and its odd order, primary decomposition,
the 2-primary part, and whether that part is trivial.
-/

namespace OMA.S_mo_137536

theorem main : ∀ (G : Type) [CommGroup G] (g : G),
    g ∈ CommGroup.torsion G ↔ IsOfFinOrder g := by
  sorry

end OMA.S_mo_137536
