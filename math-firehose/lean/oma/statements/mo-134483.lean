import Mathlib

/-!
# A rational vector space has no torsion

Source: https://mathoverflow.net/questions/134483
Credit: @vince-gonzalez

The post defines a rational homology manifold by the local cohomology condition
`H^i_{x}(X, ℚ) = ℚ` for `i = 2 dim X` and zero otherwise, and asks how Poincaré duality is proved
for this class and where it is written up.

Formalized here is the property of rational coefficients that the definition turns on: in a vector
space over `ℚ`, if a nonzero natural number annihilates a vector then the vector is zero. This is
why the local cohomology is required with `ℚ` coefficients rather than `ℤ`: over `ℚ` there is no
torsion for the duality pairing to be spoiled by.

NOT captured: algebraic varieties, local cohomology, the dimension condition, Poincaré duality
itself, intersection homology, and the reference the post asks for.
-/

namespace OMA.S_mo_134483

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ) (v : V),
    n ≠ 0 → n • v = 0 → v = 0 := by
  sorry

end OMA.S_mo_134483
