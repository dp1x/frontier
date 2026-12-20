import Mathlib

/-!
# The modular group acts on the upper half plane

Source: https://mathoverflow.net/questions/483607
Credit: @vince-gonzalez

The post asks about the geometry and topology of Fuchsian character varieties, where a Fuchsian
group is a discrete subgroup of $PSL(2,\mathbb{R})$ acting on the hyperbolic plane.

Formalized here is the action those varieties are built on: a point of the upper half plane has
positive imaginary part, and the image of such a point under an element of the modular group again
has positive imaginary part, so the action is well defined on the hyperbolic plane.

NOT captured: discreteness, Fuchsian groups as subgroups of $PSL(2,\mathbb{R})$, the character
variety, its topology, and the geometric questions the post asks about it.
-/

namespace OMA.S_mo_483607

theorem main : ∀ (z : UpperHalfPlane) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ),
    0 < z.im ∧ 0 < (g • z).im := by
  sorry

end OMA.S_mo_483607
