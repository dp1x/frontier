import Mathlib

/-!
# Associator calculus in an alternative ring (Artin–Zorn, step 1)

Pure `ℤ` identities in a `NonAssocRing`: no division by 2 anywhere, so every lemma
below is valid in characteristic 2 as well. Sources: Schafer, *An Introduction to
Nonassociative Algebras*, Ch. III §1; Zhevlakov–Slin'ko–Shestakov–Shirshov,
*Rings that are Nearly Associative*, Ch. 2 §1.
-/

namespace ArtinZorn

variable {A : Type*} [NonAssocRing A]

/-- The associator `[x, y, z] = (x*y)*z - x*(y*z)`. -/
def assoc (x y z : A) : A := (x * y) * z - x * (y * z)

theorem assoc_add_left (x y z w : A) :
    assoc (x + y) z w = assoc x z w + assoc y z w := by
  simp only [assoc, add_mul, mul_add]
  abel

theorem assoc_add_mid (x y z w : A) :
    assoc x (y + z) w = assoc x y w + assoc x z w := by
  simp only [assoc, add_mul, mul_add]
  abel

theorem assoc_add_right (x y z w : A) :
    assoc x y (z + w) = assoc x y z + assoc x y w := by
  simp only [assoc, add_mul, mul_add]
  abel

/-- Left alternativity says `[x, x, y] = 0`. -/
theorem assoc_left_alt (hLeftAlt : ∀ x y : A, x * (x * y) = (x * x) * y)
    (x y : A) : assoc x x y = 0 := by
  show (x * x) * y - x * (x * y) = 0
  rw [hLeftAlt x y, sub_self]

/-- Right alternativity says `[x, y, y] = 0`. -/
theorem assoc_right_alt (hRightAlt : ∀ x y : A, (x * y) * y = x * (y * y))
    (x y : A) : assoc x y y = 0 := by
  show (x * y) * y - x * (y * y) = 0
  rw [hRightAlt x y, sub_self]

/-- Polarizing left alternativity: `[·, ·, y]` is skew in the first two slots. -/
theorem assoc_swap_12 (hLeftAlt : ∀ x y : A, x * (x * y) = (x * x) * y)
    (x y z : A) : assoc x z y = -assoc z x y := by
  have h := assoc_left_alt hLeftAlt (x + z) y
  rw [assoc_add_left, assoc_add_mid, assoc_add_mid, assoc_left_alt hLeftAlt x y,
    assoc_left_alt hLeftAlt z y, add_zero, zero_add] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Polarizing right alternativity: `[x, ·, ·]` is skew in the last two slots. -/
theorem assoc_swap_23 (_hRightAlt : ∀ x y : A, (x * y) * y = x * (y * y))
    (y x z : A) : assoc y x z = -assoc y z x := by
  have h : assoc y (x + z) (x + z) = 0 := by
    have h' := assoc_right_alt _hRightAlt y (x + z)
    exact h'
  rw [assoc_add_mid, assoc_add_right, assoc_add_right, assoc_right_alt _hRightAlt y x,
    assoc_right_alt _hRightAlt y z, add_zero, zero_add] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Flexibility, valid in characteristic 2: `[x, y, x] = -[x, x, y] = 0`. -/
theorem assoc_flex (hLeftAlt : ∀ x y : A, x * (x * y) = (x * x) * y)
    (hRightAlt : ∀ x y : A, (x * y) * y = x * (y * y)) (x y : A) :
    assoc x y x = 0 := by
  have h := assoc_swap_23 hRightAlt x y x
  rw [h, assoc_left_alt hLeftAlt, neg_zero]

/-- The associator is cyclically symmetric. -/
theorem assoc_cyc (hLeftAlt : ∀ x y : A, x * (x * y) = (x * x) * y)
    (hRightAlt : ∀ x y : A, (x * y) * y = x * (y * y)) (x y z : A) :
    assoc x y z = assoc y z x := by
  calc assoc x y z = -assoc y x z := assoc_swap_12 hLeftAlt x z y
    _ = assoc y z x := by rw [assoc_swap_23 hRightAlt y x z, neg_neg]

/-- Skew-symmetry in slots 1 and 3. -/
theorem assoc_swap_13 (hLeftAlt : ∀ x y : A, x * (x * y) = (x * x) * y)
    (hRightAlt : ∀ x y : A, (x * y) * y = x * (y * y)) (x y z : A) :
    assoc x y z = -assoc z y x := by
  rw [assoc_cyc hLeftAlt hRightAlt x y z]
  exact assoc_swap_12 hLeftAlt y x z

/-- **Teichmüller identity**, true in every `NonAssocRing` by pure expansion. -/
theorem teichmuller (w x y z : A) :
    assoc (w * x) y z - assoc w (x * y) z + assoc w x (y * z)
      = w * assoc x y z + assoc w x y * z := by
  simp only [assoc, mul_sub, sub_mul]
  abel

/-! ### Moufang identities — derivation TODO (see `PROOF_PLAN.md`)

In an alternative ring the following hold over `ℤ` (no `1/2`), by Bruck–Kleinfeld /
Schafer Ch. III §1 from Teichmüller + skew-symmetry above. The exact 6-line
derivation (via `assoc (x*y) x z = x * assoc x y z` and `assoc x (x*y) z = -x * assoc x y z`
type identities) is the next milestone; statements are recorded here so `Artin.lean`
can be developed against them. -/

theorem moufang_left (_hLeftAlt : ∀ x y : A, x * (x * y) = (x * x) * y)
    (_hRightAlt : ∀ x y : A, (x * y) * y = x * (y * y)) (x y z : A) :
    x * (y * (x * z)) = ((x * y) * x) * z := by
  sorry

theorem moufang_right (_hLeftAlt : ∀ x y : A, x * (x * y) = (x * x) * y)
    (_hRightAlt : ∀ x y : A, (x * y) * y = x * (y * y)) (x y z : A) :
    ((z * x) * y) * x = z * (x * (y * x)) := by
  sorry

theorem moufang_middle (_hLeftAlt : ∀ x y : A, x * (x * y) = (x * x) * y)
    (_hRightAlt : ∀ x y : A, (x * y) * y = x * (y * y)) (x y z : A) :
    (x * y) * (z * x) = x * ((y * z) * x) := by
  sorry

end ArtinZorn
