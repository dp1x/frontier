import Solution.ArtinZorn.Assoc

/-- **Artin–Zorn theorem**. See `Challenge.lean` for the audited statement.

Proof route (in progress, see `PROOF_PLAN.md`): `Assoc.lean` (associator calculus,
done) → Artin's theorem that a 2-generated subring of an alternative ring is
associative (`Artin.lean`, TODO) → Zorn's maximal-subfield argument reusing Mathlib's
`littleWedderburn` (`Zorn.lean`, TODO). -/
theorem artin_zorn
    {A : Type*} [NonAssocRing A] [Finite A] [Nontrivial A] [NoZeroDivisors A]
    (hLeftAlt : ∀ x y : A, x * (x * y) = (x * x) * y)
    (hRightAlt : ∀ x y : A, (x * y) * y = x * (y * y)) :
    (∀ x y z : A, (x * y) * z = x * (y * z)) ∧ (∀ x y : A, x * y = y * x) := by
  sorry
