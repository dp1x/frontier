import Mathlib.Computability.Partrec
import Mathlib.Data.Rat.Defs
import Mathlib.SetTheory.Ordinal.Family

/-!
# A Harrison order among maximal chains of Δ⁰₂ many-one degrees

Keshav Srinivasan, MathOverflow 447793
https://mathoverflow.net/questions/447793

This states the specific question about order type ω₁^CK · (1 + η).
The Shoenfield limit lemma permits using computable Boolean
approximations for Δ⁰₂ subsets of ℕ. A chain uses at most one set per
many-one degree. Its maximality is expressed by requiring every
Δ⁰₂ set comparable with the chain to have a representative in it.

The Church–Kleene ordinal is the supremum of the order types of
computable well-orders on ℕ. Use one block of that ordinal type for
each element of a singleton followed by the rational order.

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_447793

def DeltaTwo (A : Set ℕ) : Prop :=
  ∃ approx : ℕ → ℕ → Bool, Computable₂ approx ∧
    ∀ n : ℕ, ∃ start : ℕ, ∀ t : ℕ, start ≤ t → (approx n t = true ↔ n ∈ A)

def ManyOneLE (A B : Set ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ ∀ n : ℕ, n ∈ A ↔ f n ∈ B

def ManyOneLT (A B : Set ℕ) : Prop :=
  ManyOneLE A B ∧ ¬ ManyOneLE B A

def MaximalChain (C : Set (Set ℕ)) : Prop :=
  (∀ A ∈ C, DeltaTwo A) ∧
  (∀ A ∈ C, ∀ B ∈ C, A ≠ B → ManyOneLT A B ∨ ManyOneLT B A) ∧
  ∀ A : Set ℕ, DeltaTwo A →
    (∀ B ∈ C, ManyOneLE A B ∨ ManyOneLE B A) →
    ∃ B ∈ C, ManyOneLE A B ∧ ManyOneLE B A

structure ComputableWellOrder where
  compare : ℕ → ℕ → Bool
  computable : Computable₂ compare
  wellOrder : IsWellOrder ℕ (fun a b => compare a b = true)

noncomputable def churchKleene : Ordinal.{0} :=
  ⨆ w : ComputableWellOrder, @Ordinal.type ℕ (fun a b => w.compare a b = true) w.wellOrder

abbrev HarrisonCarrier := (Unit ⊕ ℚ) × churchKleene.ToType

def blockLt : (Unit ⊕ ℚ) → (Unit ⊕ ℚ) → Prop
  | .inl _, .inr _ => True
  | .inr a, .inr b => a < b
  | _, _ => False

def harrisonLt (x y : HarrisonCarrier) : Prop :=
  blockLt x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

theorem main : ∃ C : Set (Set ℕ), MaximalChain C ∧
    ∃ e : HarrisonCarrier ≃ ↥C,
      ∀ x y : HarrisonCarrier, harrisonLt x y ↔ ManyOneLT (e x).1 (e y).1 := by
  sorry

end OMA.S_mo_447793
