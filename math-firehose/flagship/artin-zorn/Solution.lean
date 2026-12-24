import Solution.ArtinZorn.Main

/-- Root-namespace wrapper matching the locked `Challenge.lean` declaration. -/
theorem artin_zorn
    {A : Type*} [NonAssocRing A] [Finite A] [Nontrivial A] [NoZeroDivisors A]
    (hLeftAlt : ∀ x y : A, x * (x * y) = (x * x) * y)
    (hRightAlt : ∀ x y : A, (x * y) * y = x * (y * y)) :
    (∀ x y z : A, (x * y) * z = x * (y * z)) ∧ (∀ x y : A, x * y = y * x) := by
  exact ArtinZorn.artin_zorn hLeftAlt hRightAlt
