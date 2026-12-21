import Mathlib

/-!
# A simple group has no proper non-trivial normal subgroup

Source: https://mathoverflow.net/questions/344519
Credit: @vince-gonzalez

The post asks whether the commensurator of a tree lattice in the colour-preserving automorphism
group of a regular tree is a simple group.

Formalized here is the defining property the answer would have to establish: in a simple group every
normal subgroup is either trivial or the whole group. Showing simplicity of the commensurator means
exactly ruling out anything in between.

NOT captured: regular trees, their automorphism groups, lattices in those groups, the commensurator
construction, and whether it is in fact simple.
-/

namespace OMA.S_mo_344519

theorem main : ∀ (G : Type) [Group G] [IsSimpleGroup G] (H : Subgroup G), H.Normal →
    H = ⊥ ∨ H = ⊤ := by
  sorry

end OMA.S_mo_344519
