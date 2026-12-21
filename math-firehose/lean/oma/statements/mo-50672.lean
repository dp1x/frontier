import Mathlib

/-!
# Rationality of the quasi-fixed point count of a polynomial map

Source: https://mathoverflow.net/questions/50672/quasi-fixed-points-of-a-polynomial-map
Credit: @saphitv

For integer polynomials in two variables, count the points over the algebraic
closure of the prime field where the polynomial map agrees with the kth
iterate of Frobenius. Mark Sapir asks whether the counts have a rational
ordinary generating function.

The series starts at a sufficiently large exponent. Early counts can be
infinite: when both coordinate polynomials are the pth powers of their
coordinates, every point satisfies the equations at k = 1. Adding or
removing finitely many finite coefficients preserves rationality.
-/

namespace OMA.S_mo_50672

/-- The solutions of the two quasi-fixed point equations at exponent `k`. -/
def quasiFixedPoints (p : ℕ) [Fact p.Prime] (f g : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    Set (AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) :=
  {z |
    f.eval₂ (Int.castRingHom _) ![z.1, z.2] = z.1 ^ (p ^ k) ∧
    g.eval₂ (Int.castRingHom _) ![z.1, z.2] = z.2 ^ (p ^ k)}

/-- The finite quasi-fixed point counts have a rational generating function
from some exponent onward. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (f g : MvPolynomial (Fin 2) ℤ),
    ∃ start : ℕ,
      (∀ k ≥ start, (quasiFixedPoints p f g k).Finite) ∧
      ∃ numerator denominator : Polynomial ℚ, denominator.coeff 0 ≠ 0 ∧
        denominator.toPowerSeries *
            PowerSeries.mk (fun k => ((quasiFixedPoints p f g (start + k)).ncard : ℚ)) =
          numerator.toPowerSeries := by
  sorry

end OMA.S_mo_50672
