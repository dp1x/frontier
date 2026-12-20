import Mathlib

/-!
# Rank-one elliptic curves of prime conductor

Source: https://mathoverflow.net/questions/426338
Credit: @Genshin-Gamer1

The question concerns all elliptic curves over ℚ, not just the examples in the database.
The local conductor exponent is zero for good reduction, one for multiplicative
reduction (split or nonsplit), and at least two for additive reduction.
See https://www.lmfdb.org/knowledge/show/ec.conductor.
-/

namespace OMA.S_mo_426338

/-- The conductor is a single prime p to the first power. Reduction is tested
on a minimal equation over the local integers at each prime q. -/
def HasPrimeConductor (E : WeierstrassCurve ℚ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∀ (q : ℕ) [Fact q.Prime],
    let W := (E.baseChange ℚ_[q]).minimal ℤ_[q]
    if q = p then W.HasMultiplicativeReduction ℤ_[q] else W.HasGoodReduction ℤ_[q]

/-- Does every elliptic curve over ℚ of rank one and prime conductor have
trivial rational torsion? -/
theorem main :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      Module.finrank ℤ E.toAffine.Point = 1 → HasPrimeConductor E →
      ∀ (P : E.toAffine.Point) (n : ℕ), 0 < n → n • P = 0 → P = 0 := by
  sorry

end OMA.S_mo_426338
