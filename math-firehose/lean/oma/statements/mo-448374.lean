import Mathlib

/-!
# A closed subset of a compact space is compact

Source: https://mathoverflow.net/questions/448374
Credit: @vince-gonzalez

The post asks whether closed subsets of the generalised Cantor space $2^\kappa$, under the bounded
support topology, have a certain property for regular uncountable $\kappa$.

Formalized here is the fact about closed subsets that such questions start from: in a compact space
every closed subset is compact. For $2^\kappa$ with the product topology this is what gives the
closed sets their tree representation, which the post's argument works with.

NOT captured: the generalised Cantor space, the less-than-box or bounded support topology, the
regularity of $\kappa$, and the property of closed subsets the post is asking about. Note that
$2^\kappa$ is compact in the product topology but not in the bounded support topology of the post.
-/

namespace OMA.S_mo_448374

theorem main : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (s : Set X),
    IsClosed s → IsCompact s := by
  sorry

end OMA.S_mo_448374
