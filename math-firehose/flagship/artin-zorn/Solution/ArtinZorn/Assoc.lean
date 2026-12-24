import Mathlib

/-!
# Associator calculus and Moufang identities for alternative rings

Adapted for this standalone project from the Apache-2.0 LeanPool
`CompositionAlgebrasOverRings.Nonassociative.Alternative` development
(Skip Garibaldi, Mathlib v4.36.0) and Schafer, *An Introduction to
Nonassociative Algebras*, Ch. III. Every identity here is characteristic-free.
-/

namespace ArtinZorn

universe u

section AssociatorAdditivity

variable {α : Type u} [NonUnitalNonAssocRing α]

@[simp] theorem associator_add_left (x y z w : α) :
    associator (x + y) z w = associator x z w + associator y z w := by
  simp [associator, add_mul]; abel

@[simp] theorem associator_add_mid (x y z w : α) :
    associator x (y + z) w = associator x y w + associator x z w := by
  simp [associator, add_mul, mul_add]; abel

@[simp] theorem associator_add_right (x y z w : α) :
    associator x y (z + w) = associator x y z + associator x y w := by
  simp [associator, mul_add]; abel

@[simp] theorem associator_neg_left (x y z : α) :
    associator (-x) y z = -associator x y z := by
  simp [associator, neg_mul]; abel

@[simp] theorem associator_neg_mid (x y z : α) :
    associator x (-y) z = -associator x y z := by
  simp [associator, mul_neg, neg_mul]; abel

@[simp] theorem associator_neg_right (x y z : α) :
    associator x y (-z) = -associator x y z := by
  simp [associator, mul_neg]; abel

@[simp] theorem associator_zero_left (y z : α) : associator 0 y z = 0 := by simp [associator]

@[simp] theorem associator_zero_mid (x z : α) : associator x 0 z = 0 := by simp [associator]

@[simp] theorem associator_zero_right (x y : α) : associator x y 0 = 0 := by simp [associator]

/-- The associator vanishes exactly when the two bracketings agree. -/
theorem associator_eq_zero_iff (x y z : α) :
    associator x y z = 0 ↔ (x * y) * z = x * (y * z) := by
  simp [associator, sub_eq_zero]

end AssociatorAdditivity

/-- An **alternative** multiplication: the associator vanishes whenever two adjacent arguments
coincide. Stated on `[Mul α]` as a `Prop` mixin, following `IsJordan`. -/
class IsAlternative (α : Type u) [Mul α] : Prop where
  /-- Left alternative law: `a * (a * b) = (a * a) * b`. -/
  left_alt : ∀ a b : α, a * (a * b) = (a * a) * b
  /-- Right alternative law: `(b * a) * a = b * (a * a)`. -/
  right_alt : ∀ a b : α, (b * a) * a = b * (a * a)

namespace IsAlternative

section Mul
variable {α : Type u} [Mul α] [IsAlternative α]

theorem mul_mul_self_left (a b : α) : a * (a * b) = (a * a) * b := IsAlternative.left_alt a b

theorem mul_self_mul_right (a b : α) : (b * a) * a = b * (a * a) := IsAlternative.right_alt a b

end Mul

/-- Every associative multiplication is alternative. This single instance replaces what a bundled
hierarchy would need four instances for. -/
instance (priority := 100) _root_.Semigroup.isAlternative (α : Type u) [Semigroup α] :
    IsAlternative α where
  left_alt a b := (mul_assoc a a b).symm
  right_alt a b := mul_assoc b a a

section Ring
variable {α : Type u} [NonUnitalNonAssocRing α] [IsAlternative α]

/-- The associator vanishes when the first two arguments coincide. -/
theorem associator_self_left (a b : α) : associator a a b = 0 := by
  simp [associator, mul_mul_self_left]

/-- The associator vanishes when the last two arguments coincide. -/
theorem associator_self_right (a b : α) : associator b a a = 0 := by
  simp [associator, mul_self_mul_right]

/-! ### The associator is alternating

Linearizations of the two alternative laws. Additivity only — valid in characteristic 2. -/

/-- Linearized left alternative law: `⁅a, b, c⁆ + ⁅b, a, c⁆ = 0`. -/
theorem associator_add_swap_left (a b c : α) :
    associator a b c + associator b a c = 0 := by
  have h := associator_self_left (a + b) c
  rw [associator_add_left, associator_add_mid, associator_add_mid,
    associator_self_left, associator_self_left, zero_add, add_zero] at h
  exact h

/-- Swapping the first two arguments negates the associator. -/
theorem associator_swap_left (a b c : α) : associator a b c = -associator b a c :=
  eq_neg_of_add_eq_zero_left (associator_add_swap_left a b c)

/-- Linearized right alternative law: `⁅a, b, c⁆ + ⁅a, c, b⁆ = 0`. -/
theorem associator_add_swap_right (a b c : α) :
    associator a b c + associator a c b = 0 := by
  have h := associator_self_right (b + c) a
  rw [associator_add_mid, associator_add_right, associator_add_right,
    associator_self_right, associator_self_right, zero_add, add_zero] at h
  exact h

/-- Swapping the last two arguments negates the associator. -/
theorem associator_swap_right (a b c : α) : associator a b c = -associator a c b :=
  eq_neg_of_add_eq_zero_left (associator_add_swap_right a b c)

/-- The associator vanishes when the first and third arguments coincide. -/
theorem associator_self_mid (a b : α) : associator a b a = 0 := by
  rw [associator_swap_left a b a, associator_self_right, neg_zero]

/-- **Flexible law**: `(a * b) * a = a * (b * a)`. -/
theorem flexible (a b : α) : (a * b) * a = a * (b * a) :=
  (associator_eq_zero_iff a b a).mp (associator_self_mid a b)

/-! ### Linearized alternative laws, multiplicative form -/

/-- `a * (b * x) + b * (a * x) = (a * b) * x + (b * a) * x`. -/
theorem left_alt_linearized (a b x : α) :
    a * (b * x) + b * (a * x) = (a * b) * x + (b * a) * x := by
  calc
    a * (b * x) + b * (a * x) =
        ((a * b) * x - associator a b x) +
          ((b * a) * x - associator b a x) := by
      simp only [associator]
      abel
    _ = (a * b) * x + (b * a) * x -
        (associator a b x + associator b a x) := by
      abel
    _ = (a * b) * x + (b * a) * x := by
      rw [associator_add_swap_left]
      simp

/-- `(x * a) * b + (x * b) * a = x * (a * b) + x * (b * a)`. -/
theorem right_alt_linearized (x a b : α) :
    (x * a) * b + (x * b) * a = x * (a * b) + x * (b * a) := by
  calc
    (x * a) * b + (x * b) * a =
        (x * (a * b) + associator x a b) +
          (x * (b * a) + associator x b a) := by
      simp only [associator]
      abel
    _ = x * (a * b) + x * (b * a) +
        (associator x a b + associator x b a) := by
      abel
    _ = x * (a * b) + x * (b * a) := by
      rw [associator_add_swap_right]
      simp

end Ring

/-- The opposite of an alternative multiplication is alternative: the two laws swap. -/
instance {α : Type u} [Mul α] [IsAlternative α] : IsAlternative αᵐᵒᵖ where
  left_alt a b := by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
    change MulOpposite.op ((b * a) * a) = MulOpposite.op (b * (a * a))
    rw [mul_self_mul_right]
  right_alt a b := by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
    change MulOpposite.op (a * (a * b)) = MulOpposite.op ((a * a) * b)
    rw [mul_mul_self_left]

end IsAlternative

namespace IsAlternative

variable {α : Type u} [NonUnitalNonAssocRing α] [IsAlternative α]

/-- **Right Moufang identity**: `((c * a) * b) * a = c * (a * (b * a))`.

Expand `((c a) b) a` by the linearized left alternative law at `(c a, b, a)`, and then `(c a)(b a)`
by the linearized right alternative law at `(c, a, b a)`; the right alternative law turns `(c a) a`
and `(b a) a` into `c a²` and `b a²`. What remains beside `c (a (b a))` is
`c (b a²) + b (c a²) - ((c (b a)) a + (b (c a)) a)`, which vanishes because both sums equal
`(c b) a² + (b c) a²`: the first by the linearized left law at `(c, b, a²)`, the second by the
linearized left law at `(c, b, a)` multiplied on the right by `a`, and the right alternative law. -/
theorem right_moufang (a b c : α) :
    ((c * a) * b) * a = c * (a * (b * a)) := by
  have key : c * (b * (a * a)) + b * (c * (a * a)) = (c * (b * a)) * a + (b * (c * a)) * a := by
    rw [left_alt_linearized c b (a * a), ← mul_self_mul_right a (c * b),
      ← mul_self_mul_right a (b * c), ← add_mul, ← left_alt_linearized c b a, add_mul]
  have h₁ := left_alt_linearized (c * a) b a
  have h₂ := right_alt_linearized c a (b * a)
  rw [mul_self_mul_right a c] at h₁
  rw [mul_self_mul_right a b] at h₂
  calc ((c * a) * b) * a
      = (c * a) * (b * a) + b * (c * (a * a)) - (b * (c * a)) * a := eq_sub_of_add_eq h₁.symm
    _ = c * (a * (b * a)) + (c * (b * (a * a)) + b * (c * (a * a)))
          - ((c * (b * a)) * a + (b * (c * a)) * a) := by rw [eq_sub_of_add_eq h₂]; abel
    _ = c * (a * (b * a)) := by rw [key, add_sub_cancel_right]

/-- **Left Moufang identity**: `a * (b * (a * c)) = ((a * b) * a) * c`.

Proved by applying `right_moufang` in the opposite ring. -/
theorem left_moufang (a b c : α) :
    a * (b * (a * c)) = ((a * b) * a) * c := by
  have h := right_moufang (MulOpposite.op a) (MulOpposite.op b) (MulOpposite.op c)
  simp only [← MulOpposite.op_mul] at h
  exact MulOpposite.op_injective h

/-- **Middle Moufang identity**: `(a * b) * (c * a) = a * ((b * c) * a)`.

This is the form consumed by `GPR 18.1` in the Cayley–Dickson construction. -/
theorem middle_moufang (a b c : α) :
    (a * b) * (c * a) = a * ((b * c) * a) := by
  -- Cyclic form of the alternating property.
  have h_cyclic : ∀ x y z : α,
      (y * z) * x - y * (z * x) = (z * x) * y - z * (x * y) := by
    intro x y z
    change associator y z x = associator z x y
    calc
      associator y z x = -associator y x z := associator_swap_right y z x
      _ = associator x y z := by
        rw [associator_swap_left y x z, neg_neg]
      _ = -associator x z y := associator_swap_right x y z
      _ = associator z x y := (associator_swap_left z x y).symm
  have h_linearized := right_alt_linearized a b (c * a)
  have h_extra : (a * (c * a)) * b = a * (c * (a * b)) := by
    calc
      (a * (c * a)) * b = ((a * c) * a) * b :=
        congrArg (· * b) (flexible a c).symm
      _ = a * (c * (a * b)) := (left_moufang a c b).symm
  rw [h_extra] at h_linearized
  have h_cyclic_mul := congrArg (a * ·) (h_cyclic a b c)
  simp only [mul_sub] at h_cyclic_mul
  calc
    (a * b) * (c * a) =
        a * (b * (c * a)) + a * ((c * a) * b) - a * (c * (a * b)) := by
      calc
        (a * b) * (c * a) =
            (a * b) * (c * a) + a * (c * (a * b)) - a * (c * (a * b)) := by
          abel
        _ = (a * (b * (c * a)) + a * ((c * a) * b)) - a * (c * (a * b)) := by
          rw [h_linearized]
    _ = a * ((b * c) * a) := by
      calc
        a * (b * (c * a)) + a * ((c * a) * b) - a * (c * (a * b)) =
            a * (b * (c * a)) +
              (a * ((c * a) * b) - a * (c * (a * b))) := by abel
        _ = a * (b * (c * a)) +
              (a * ((b * c) * a) - a * (b * (c * a))) := by
          rw [h_cyclic_mul]
        _ = a * ((b * c) * a) := by abel

/-- A form of the right Moufang identity used in the proof of Artin's theorem
[Schafer, (3.7)]. -/
theorem associator_mul_right_self (y x c : α) :
    associator y (x * c) x = -associator y x c * x := by
  simp only [associator]
  rw [flexible, ← right_moufang x c y]
  simp only [neg_mul]
  rw [sub_mul]
  abel

/-- The linearization of `associator_mul_right_self` [Schafer, (3.8)]. -/
theorem associator_mul_right_self_linearized (y x z c : α) :
    associator y (x * c) z + associator y (z * c) x =
      -associator y x c * z - associator y z c * x := by
  have h := associator_mul_right_self y (x + z) c
  have hx := associator_mul_right_self y x c
  have hz := associator_mul_right_self y z c
  simp only [add_mul, mul_add, associator_add_mid, associator_add_right, neg_add_rev,
    neg_mul] at h
  rw [hx, hz] at h
  simp only [neg_mul] at h ⊢
  have h' := congrArg (fun w ↦
    w + associator y x c * x + associator y z c * z) h
  abel_nf at h' ⊢
  exact h'

/-- A cyclic permutation does not change an associator in an alternative ring. -/
theorem associator_cyclic (x y z : α) : associator x y z = associator y z x := by
  rw [associator_swap_left, associator_swap_right, neg_neg]

/-- Swapping the outside arguments negates an associator. -/
theorem associator_swap_outer (x y z : α) : associator x y z = -associator z y x := by
  rw [associator_cyclic, associator_cyclic, associator_swap_right]

end IsAlternative

-- Legacy/scaffold-facing Moufang theorem names, stated from the two
-- alternativity hypotheses used by `Challenge.lean`.
theorem moufang_left {A : Type*} [NonAssocRing A]
    (hLeftAlt : forall x y : A, x * (x * y) = (x * x) * y)
    (hRightAlt : forall x y : A, (x * y) * y = x * (y * y)) (x y z : A) :
    x * (y * (x * z)) = ((x * y) * x) * z := by
  letI : IsAlternative A :=
    { left_alt := hLeftAlt, right_alt := fun a b => hRightAlt b a }
  exact IsAlternative.left_moufang x y z

theorem moufang_right {A : Type*} [NonAssocRing A]
    (hLeftAlt : forall x y : A, x * (x * y) = (x * x) * y)
    (hRightAlt : forall x y : A, (x * y) * y = x * (y * y)) (x y z : A) :
    ((z * x) * y) * x = z * (x * (y * x)) := by
  letI : IsAlternative A :=
    { left_alt := hLeftAlt, right_alt := fun a b => hRightAlt b a }
  exact IsAlternative.right_moufang x y z

theorem moufang_middle {A : Type*} [NonAssocRing A]
    (hLeftAlt : forall x y : A, x * (x * y) = (x * x) * y)
    (hRightAlt : forall x y : A, (x * y) * y = x * (y * y)) (x y z : A) :
    (x * y) * (z * x) = x * ((y * z) * x) := by
  letI : IsAlternative A :=
    { left_alt := hLeftAlt, right_alt := fun a b => hRightAlt b a }
  exact IsAlternative.middle_moufang x y z

end ArtinZorn
