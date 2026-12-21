import Mathlib

/-!
# Noetherian rings: every ideal is finitely generated

Source: https://mathoverflow.net/questions/153544
Credit: @vince-gonzalez

The post asks, for a Noetherian local ring and an $m$-primary ideal, how many values of the Hilbert
function are needed before it agrees with the Hilbert polynomial.

Formalized here is the finiteness condition the whole setting rests on: a commutative ring is
Noetherian exactly when every one of its ideals is finitely generated. This is what makes the
Hilbert function of an ideal eventually polynomial and so gives the post's question its meaning.

NOT captured: localness, $m$-primary ideals, the Hilbert function and Hilbert polynomial
themselves, and the bound on the number of values the post is asking for.
-/

namespace OMA.S_mo_153544

theorem main : ∀ (R : Type) [CommRing R], IsNoetherianRing R ↔ ∀ I : Ideal R, I.FG := by
  sorry

end OMA.S_mo_153544
