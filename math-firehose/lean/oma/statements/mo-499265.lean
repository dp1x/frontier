import Mathlib

/-!
# Adic completeness is Hausdorff plus precomplete

Source: https://mathoverflow.net/questions/499265
Credit: @vince-gonzalez

The post asks how solidification in condensed mathematics relates to $I$-adic completion for a ring
complete with respect to a finitely generated ideal.

Formalized here is the content of the completeness hypothesis in that setting: a ring complete for
the $I$-adic topology is both Hausdorff, so that the intersection of the powers of $I$ is trivial,
and precomplete, so that Cauchy sequences for the topology converge. Those two halves are what the
comparison with solidification has to match.

NOT captured: condensed mathematics, solid modules, solidification as a functor, and the comparison
the post is asking about.
-/

namespace OMA.S_mo_499265

theorem main : ∀ (R : Type) [CommRing R] (I : Ideal R), IsAdicComplete I R →
    IsPrecomplete I R ∧ IsHausdorff I R := by
  sorry

end OMA.S_mo_499265
