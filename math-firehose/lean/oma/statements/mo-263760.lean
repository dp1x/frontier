import Mathlib

/-!
Source: https://mathoverflow.net/questions/263760

Does the zeta function of the projective closure of homogeneous symbolic determinants
have numerator and denominator degrees bounded by an exponential of a polynomial in m?
The affine cone is defined by all polynomial relations among the coefficient vectors of
symbolic determinants. Dividing the nonzero rational vector count by the multiplicative
scalars counts the rational projective points.
-/

namespace OMA.S_mo_263760

open scoped BigOperators

abbrev Variables (m : ℕ) := Fin m × Fin m
abbrev CoeffIndex (m : ℕ) := Variables m → Fin (m + 1)

noncomputable def determinantPolynomial {m : ℕ} {K : Type*} [Field K]
    (A : Variables m → Variables m → K) : MvPolynomial (Variables m) K :=
  (Matrix.of (fun i j : Fin m => ∑ v : Variables m, MvPolynomial.C (A (i, j) v) * MvPolynomial.X v)).det

noncomputable def coefficients {m : ℕ} {K : Type*} [Field K]
    (f : MvPolynomial (Variables m) K) (e : CoeffIndex m) : K :=
  f.coeff (Finsupp.equivFunOnFinite.symm (fun v => (e v).val))

def InDeterminantCone {m : ℕ} {K : Type*} [Field K] (x : CoeffIndex m → K) : Prop :=
  ∀ P : MvPolynomial (CoeffIndex m) K,
    (∀ A : Variables m → Variables m → K,
      MvPolynomial.eval (coefficients (determinantPolynomial A)) P = 0) →
    MvPolynomial.eval x P = 0

noncomputable def projectivePointCount (m p r n : ℕ) [Fact p.Prime] : ℕ := by
  let K := GaloisField p (r * n)
  exact Nat.card {x : CoeffIndex m → K // x ≠ 0 ∧
    InDeterminantCone (fun e => algebraMap K (AlgebraicClosure K) (x e))} / (p ^ (r * n) - 1)

noncomputable def zetaSeries (m p r : ℕ) [Fact p.Prime] : PowerSeries ℚ :=
  PowerSeries.subst (PowerSeries.mk (fun n => (projectivePointCount m p r n : ℚ) / (n : ℚ)))
    (PowerSeries.exp ℚ)

theorem main :
    ∃ C k : ℕ, 0 < C ∧ ∀ (m p r : ℕ) [Fact p.Prime], 0 < m → 0 < r →
      ∃ P Q : Polynomial ℚ, Q.coeff 0 = 1 ∧
        P.natDegree ≤ 2 ^ (C * (m + 1) ^ k) ∧ Q.natDegree ≤ 2 ^ (C * (m + 1) ^ k) ∧
        (Q : PowerSeries ℚ) * zetaSeries m p r = (P : PowerSeries ℚ) := by
  sorry

end OMA.S_mo_263760
