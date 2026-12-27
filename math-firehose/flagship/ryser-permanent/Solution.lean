import Solution.RyserPermanent.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem ryser_permanent {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.permanent =
      ∑ S : Finset (Fin n),
        (-1 : R) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, A i j := by
  exact RyserPermanent.ryser_permanent_aux A
