import Mathlib

/-!
# A strictly monotone map of ordinals never moves an ordinal down

Source: https://mathoverflow.net/questions/109636
Credit: @vince-gonzalez

The post asks how far a tower of internal ultrapower embeddings can be continued, taking seed hulls
of seed hulls and iterating.

Formalized here is the constraint every embedding in such a tower obeys on the ordinals: a strictly
monotone map from ordinals to ordinals satisfies `a ≤ f a` for every `a`. An elementary embedding
restricts to such a map, and its critical point is the least ordinal where this inequality is
strict, so this is the fact that makes the critical point well defined and keeps a tower of
embeddings from descending.

NOT captured: elementary embeddings, supercompactness, ultrapowers, seed hulls, the inner models
`M` and `M₀`, the composition `j = k ∘ j₀`, and the question of how deep the tower goes.
-/

namespace OMA.S_mo_109636

theorem main : ∀ (f : Ordinal → Ordinal), StrictMono f → ∀ a, a ≤ f a := by
  sorry

end OMA.S_mo_109636
