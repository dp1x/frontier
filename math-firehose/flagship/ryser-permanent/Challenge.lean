import Mathlib

/-- **Ryser's permanent formula (1963).** For any `n × n` matrix `A` over any
    commutative ring `R` (including `n = 0` and nonzero characteristic),
    `A.permanent = ∑ S : Finset (Fin n), (-1) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, A i j`. -/
theorem ryser_permanent {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.permanent =
      ∑ S : Finset (Fin n),
        (-1 : R) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, A i j := by
  sorry
