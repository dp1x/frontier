import Mathlib

/-!
# A complete subspace of an inner product space is complemented

Source: https://mathoverflow.net/questions/184288
Credit: @vince-gonzalez

The post asks whether a Banach space in which every Hilbertian subspace is complemented, with
uniformly bounded projections, must itself be close to a Hilbert space.

Formalized here is the fact that makes the hypothesis automatic inside a Hilbert space: a complete
subspace and its orthogonal complement are complements of one another. The post's question is
whether a Banach space can have this property for all its Hilbertian subspaces without being
Hilbertian itself.

NOT captured: the Banach ambient space, uniform boundedness of the projections, and the
classification the post is asking for.
-/

namespace OMA.S_mo_184288

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [CompleteSpace K], IsCompl K (Submodule.orthogonal K) := by
  sorry

end OMA.S_mo_184288
