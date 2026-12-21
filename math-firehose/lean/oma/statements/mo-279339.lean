import Mathlib

/-!
# The Cauchy-Schwarz inequality

Source: https://mathoverflow.net/questions/279339
Credit: @vince-gonzalez

The post asks how to define a capacity with respect to a positivity preserving bilinear form on a
Hilbert space over a locally compact measure space.

Formalized here is the bound that makes such a form continuous, and so a capacity definable from it:
for any two vectors of a real inner product space, the absolute value of their inner product is at
most the product of their norms. Continuity in this sense is what lets the form be extended from a
dense subspace to the whole space, which is the first step in defining a capacity from it.

NOT captured: the measure space, positivity preservation, the specific form, the extension to the
Dirichlet-form setting, and the definition of capacity the post is asking for.
-/

namespace OMA.S_mo_279339

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H),
    |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := by
  sorry

end OMA.S_mo_279339
