import Mathlib

/-!
# The resolvent bound behind the Borel transform

Source: https://mathoverflow.net/questions/396645
Credit: @vince-gonzalez

The post asks whether "Borel transform" is the right name for the map sending a probability measure
$\mu$ on the reals to $F_\mu(z) = \int (z-t)^{-1} d\mu(t)$, defined off the real axis.

Formalized here is the estimate that makes that integral well defined in the upper half plane: for a
complex number $z$ with positive imaginary part and any real $t$, the modulus of $z - t$ is at least
the imaginary part of $z$, and in particular $z - t$ is non-zero. This is what bounds the integrand
uniformly in $t$ and so makes the transform exist for every finite measure.

NOT captured: the transform itself, the integral, its analyticity off the real line, the inversion
formula, and the naming question the post actually asks.
-/

namespace OMA.S_mo_396645

theorem main : ∀ z : ℂ, 0 < z.im → ∀ t : ℝ, z.im ≤ ‖z - (t : ℂ)‖ ∧ z - (t : ℂ) ≠ 0 := by
  sorry

end OMA.S_mo_396645
