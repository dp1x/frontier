import Mathlib

/-!
# Double subdivision of simplicial sets

Source: https://mathoverflow.net/questions/155879

The question asks for a simplicial-set analogue of the vertex-link criterion for PL
manifolds. Its comment thread proposes passing to an ordered simplicial complex by
applying barycentric subdivision twice, and the author asks for a proof of this
proposal. We formalize that assertion: for every simplicial set (X), its double
Kan subdivision (the extension of barycentric subdivision on standard simplices)
comes from an ordered simplicial complex.

A simplicial set comes from an ordered simplicial complex when it is isomorphic
to a simplicial subset of the nerve of a partially ordered vertex set. The subset
specifies the allowed chains of vertices, closed under faces and degeneracies.
-/

namespace OMA.S_mo_155879

open CategoryTheory

theorem main : ∀ X : SSet.{0}, ∃ (V : Type) (_ : PartialOrder V),
    ∃ f : SSet.sd.obj (SSet.sd.obj X) ⟶ nerve V, Mono f := by
  sorry

end OMA.S_mo_155879
