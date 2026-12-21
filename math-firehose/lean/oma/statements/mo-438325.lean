import Mathlib

/-!
# Schwartz functions are continuous

Source: https://mathoverflow.net/questions/438325
Credit: @vince-gonzalez

The post asks for a general procedure to apply the regularity theorem for tempered distributions,
which writes such a distribution as a weak derivative of a polynomially bounded continuous function.

Formalized here is the regularity of the test functions that theorem is stated against: every
Schwartz function on the line is continuous. Tempered distributions are the continuous functionals
on this space, so continuity of its members is what the pairing in the regularity theorem rests on.

NOT captured: tempered distributions themselves, weak derivatives, polynomial bounds, and the
procedure the post is asking for.
-/

namespace OMA.S_mo_438325

theorem main : ∀ (f : SchwartzMap ℝ ℝ), Continuous f := by
  sorry

end OMA.S_mo_438325
