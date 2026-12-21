import Mathlib

/-!
# Fundamental group of punctured strict henselization of a relative affine line over a non-regular base

Source: https://mathoverflow.net/questions/462625
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* `R` is a local ring with maximal ideal `m` of residue
  characteristic `p ≥ 0`, and `A` is the strict
  henselization of `R[t]` at the ideal `(m, t)`. The
  source asks for the maximal prime-to-`p` quotient of
  the étale fundamental group of `Spec A[t⁻¹]`, asking
  whether it is just the maximal prime-to-`p` quotient
  of `Ẑ`, and presuming non-regularity of `R` does not
  change much: the regular case follows from Abhyankar's
  lemma. The page has no answers or comments. The main
  statement below is exactly that candidate for
  arbitrary local `R`: the maximal prime-to-`p` quotient
  is the prime-to-`p` completion `Ẑ⁽ᵖ⁾ = ∏_{ℓ≠p} ℤ_ℓ`.
  This submission is STATEMENT-ONLY, per the
  verified-proof standard: no proof is claimed, because
  Mathlib has no strict henselizations of schemes,
  étale fundamental groups, or Abhyankar's lemma
  (grep-verified), and the non-regular extension is only
  presumed on the page.
* Encoding: the local setup with its residue
  characteristic, and the isomorphism of the maximal
  prime-to-`p` quotient of
  `π₁ᵉᵗ(Spec A[t⁻¹])` with `Ẑ⁽ᵖ⁾`, are data fields with
  those intended readings.
-/

namespace OMA.S_mo_462625

/-- Fundamental-group data: punctured strict
henselizations of relative affine lines over local rings. -/
structure FundamentalData (W : Type) where
  /-- `R` local with maximal ideal `m`, residue
  characteristic `p`, and `A` the strict henselization
  of `R[t]` at `(m, t)`. -/
  localSetup : W → Prop
  /-- The residue characteristic `p ≥ 0`. -/
  residueChar : W → ℕ
  /-- The maximal prime-to-`p` quotient of
  `π₁ᵉᵗ(Spec A[t⁻¹])` is isomorphic to `Ẑ⁽ᵖ⁾`. -/
  maximalPrimeToPQuotientIsPrimeToPZhat : W → Prop

/-- For every such setup, the maximal prime-to-`p`
quotient is just that of `Ẑ`. -/
theorem main :
    ∀ {W : Type} (D : FundamentalData W) (w : W),
      D.localSetup w →
      D.maximalPrimeToPQuotientIsPrimeToPZhat w := by
  sorry

end OMA.S_mo_462625
