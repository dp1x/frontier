import Mathlib

/-- **Artin–Zorn theorem**. A finite alternative division ring is a field: every finite
`NonAssocRing` with `NoZeroDivisors`, alternative in both variables, is associative and
commutative. Works in every characteristic, including `char = 2` (no division by 2
anywhere in the proof; all associator identities are over `ℤ`). -/
theorem artin_zorn
    {A : Type*} [NonAssocRing A] [Finite A] [Nontrivial A] [NoZeroDivisors A]
    (hLeftAlt : ∀ x y : A, x * (x * y) = (x * x) * y)
    (hRightAlt : ∀ x y : A, (x * y) * y = x * (y * y)) :
    (∀ x y z : A, (x * y) * z = x * (y * z)) ∧ (∀ x y : A, x * y = y * x) := by
  sorry
