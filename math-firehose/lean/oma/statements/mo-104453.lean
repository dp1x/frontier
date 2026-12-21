import Mathlib

/-!
# The ring of integers of a number field is a Dedekind domain

Source: https://mathoverflow.net/questions/104453
Credit: @vince-gonzalez

The post asks for explicit defining equations for the Leopoldt locus of a totally real Galois number
field, working with the $p$-adic completion of its ring of integers.

Formalized here is the structural fact about that ring which makes the whole construction work: the
ring of integers of a number field is a Dedekind domain, so its ideals factor uniquely into primes
and its completions at primes behave as the Leopoldt conjecture setting requires.

NOT captured: total reality, the Galois condition, the $p$-adic completion, the Leopoldt locus
itself, and the defining equations the post is asking for.
-/

namespace OMA.S_mo_104453

theorem main : ∀ (K : Type) [Field K] [NumberField K],
    IsDedekindDomain (NumberField.RingOfIntegers K) := by
  sorry

end OMA.S_mo_104453
