import OMAStatements.S_mo_145299
import Mathlib

/-!
# Reduction of mo-145299 to the value-equals-one constant problem

An expression built from I, exp, log (principal branch), and mul fails to evaluate
if and only if some log argument evaluates to 0. Because exp is never 0, I is never 0,
and the principal Complex.log satisfies Complex.log z = 0 iff z = 1 (for z != 0),
a subexpression evaluates to 0 iff it is log of an expression evaluating to 1, or a
product with a 0 factor and a defined cofactor.

Thus:
* H1: deciding whether value e = some 1 is TM2-computable (exact constant-identity
  equivalent of the problem, since value e = some 1 iff value (log e) = some 0 iff
  value (log e) is defined and value (log (log e)) is undefined);
* H2: structural recursion calling a TM2 decider for isOne is itself TM2-computable.

main proves the complete semantic equivalence between the recursive evaluator
isValidFrom/isZeroFrom and value by structural induction on Expr.
-/

namespace OMA.R_mo_145299_R1

open OMA.S_mo_145299

private def isValidAndZero (isOne : Expr → Bool) : Expr → Bool × Bool
  | .imaginaryUnit => (true, false)
  | .exp a => ((isValidAndZero isOne a).1, false)
  | .log a =>
      let r := isValidAndZero isOne a
      (r.1 && !r.2, r.1 && !r.2 && isOne a)
  | .mul a b =>
      let ra := isValidAndZero isOne a
      let rb := isValidAndZero isOne b
      (ra.1 && rb.1, ra.1 && rb.1 && (ra.2 || rb.2))

private def isValidFrom (isOne : Expr → Bool) (e : Expr) : Bool :=
  (isValidAndZero isOne e).1

/-- The exact value-equals-one constant problem is TM2-decidable. -/
def H1 : Prop :=
  ∃ isOne : Expr → Bool,
    Nonempty (Turing.TM2Computable encode (fun b : Bool => [b]) isOne) ∧
    ∀ e : Expr, isOne e = true ↔ value e = some 1

/-- Given a TM2 decider for isOne, the structural evaluator isValidFrom isOne
is TM2-computable. -/
def H2 : Prop :=
  ∀ isOne : Expr → Bool,
    Nonempty (Turing.TM2Computable encode (fun b : Bool => [b]) isOne) →
    Nonempty (Turing.TM2Computable encode (fun b : Bool => [b]) (isValidFrom isOne))

lemma isValidAndZero_spec (isOne : Expr → Bool)
    (hone : ∀ e : Expr, isOne e = true ↔ value e = some 1) :
    ∀ e : Expr,
      ((isValidAndZero isOne e).1 = true ↔ ∃ z : ℂ, value e = some z) ∧
      ((isValidAndZero isOne e).2 = true ↔ value e = some 0)
  | .imaginaryUnit => by
    constructor
    · simp only [isValidAndZero, value, true_iff]
      exact ⟨Complex.I, rfl⟩
    · simp only [isValidAndZero, value, Bool.false_eq_true, false_iff, Option.some.injEq]
      exact Complex.I_ne_zero
  | .exp a => by
    obtain ⟨iha, _⟩ := isValidAndZero_spec isOne hone a
    cases hva : value a with
    | none =>
      have hv : value (.exp a) = none := by simp only [value, hva, Option.map_none]
      have h1 : (isValidAndZero isOne a).1 = false := by
        cases hb : (isValidAndZero isOne a).1
        · rfl
        · rcases iha.mp hb with ⟨z, hz⟩
          rw [hva] at hz
          cases hz
      simp only [isValidAndZero, hv, h1, Bool.false_eq_true, false_iff, not_exists,
        reduceCtorEq, not_false_eq_true, implies_true, and_self]
    | some w =>
      have hv : value (.exp a) = some (Complex.exp w) := by
        simp only [value, hva, Option.map_some]
      have h1 : (isValidAndZero isOne a).1 = true := iha.mpr ⟨w, hva⟩
      simp only [isValidAndZero, hv, h1, true_iff, Bool.false_eq_true, false_iff,
        Option.some.injEq]
      exact ⟨⟨Complex.exp w, rfl⟩, Complex.exp_ne_zero w⟩
  | .log a => by
    obtain ⟨iha1, iha2⟩ := isValidAndZero_spec isOne hone a
    cases hva : value a with
    | none =>
      have hv : value (.log a) = none := by simp only [value, hva, Option.bind_none]
      have h1 : (isValidAndZero isOne a).1 = false := by
        cases hb : (isValidAndZero isOne a).1
        · rfl
        · rcases iha1.mp hb with ⟨z, hz⟩
          rw [hva] at hz
          cases hz
      simp only [isValidAndZero, hv, h1, Bool.false_and, Bool.false_eq_true, false_iff,
        not_exists, reduceCtorEq, not_false_eq_true, implies_true, and_self]
    | some w =>
      have h1 : (isValidAndZero isOne a).1 = true := iha1.mpr ⟨w, hva⟩
      by_cases hw : w = 0
      · subst hw
        have h2 : (isValidAndZero isOne a).2 = true := iha2.mpr hva
        have hv : value (.log a) = none := by
          simp only [value, hva, Option.bind_some, logValue]
          simp
        simp only [isValidAndZero, hv, h1, h2, Bool.not_true, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, false_iff, not_exists, reduceCtorEq,
          not_false_eq_true, implies_true, and_self]
      · have h2 : (isValidAndZero isOne a).2 = false := by
          cases hb : (isValidAndZero isOne a).2
          · rfl
          · have hz := iha2.mp hb
            rw [hva] at hz
            exact absurd (Option.some.inj hz) hw
        have hv : value (.log a) = some (Complex.log w) := by
          simp only [value, hva, Option.bind_some, logValue]
          simp [hw]
        have hlog0 : Complex.log w = 0 ↔ w = 1 := by
          constructor
          · intro hl
            have := congrArg Complex.exp hl
            rw [Complex.exp_log hw, Complex.exp_zero] at this
            exact this
          · intro hw1
            rw [hw1, Complex.log_one]
        constructor
        · simp only [isValidAndZero, hv, h1, h2, Bool.not_false, Bool.and_true, true_iff]
          exact ⟨Complex.log w, rfl⟩
        · simp only [isValidAndZero, hv, h1, h2, Bool.not_false, Bool.and_true,
            Bool.true_and, Option.some.injEq, hlog0]
          rw [hone a, hva, Option.some.injEq]
  | .mul a b => by
    obtain ⟨iha1, iha2⟩ := isValidAndZero_spec isOne hone a
    obtain ⟨ihb1, ihb2⟩ := isValidAndZero_spec isOne hone b
    cases hva : value a with
    | none =>
      have hv : value (.mul a b) = none := by simp only [value, hva]; rfl
      have h1 : (isValidAndZero isOne a).1 = false := by
        cases hb : (isValidAndZero isOne a).1
        · rfl
        · rcases iha1.mp hb with ⟨z, hz⟩
          rw [hva] at hz
          cases hz
      simp only [isValidAndZero, hv, h1, Bool.false_and, Bool.false_eq_true, false_iff,
        not_exists, reduceCtorEq, not_false_eq_true, implies_true, and_self]
    | some x =>
      cases hvb : value b with
      | none =>
        have hv : value (.mul a b) = none := by simp only [value, hva, hvb]; rfl
        have hb1 : (isValidAndZero isOne b).1 = false := by
          cases hb : (isValidAndZero isOne b).1
          · rfl
          · rcases ihb1.mp hb with ⟨z, hz⟩
            rw [hvb] at hz
            cases hz
        simp only [isValidAndZero, hv, hb1, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, false_iff, not_exists, reduceCtorEq, not_false_eq_true,
          implies_true, and_self]
      | some y =>
        have hv : value (.mul a b) = some (x * y) := by
          simp only [value, hva, hvb]; rfl
        have ha1 : (isValidAndZero isOne a).1 = true := iha1.mpr ⟨x, hva⟩
        have hb1 : (isValidAndZero isOne b).1 = true := ihb1.mpr ⟨y, hvb⟩
        constructor
        · simp only [isValidAndZero, hv, ha1, hb1, Bool.and_true, true_iff]
          exact ⟨x * y, rfl⟩
        · simp only [isValidAndZero, hv, ha1, hb1, Bool.and_true, Bool.true_and,
            Bool.or_eq_true, Option.some.injEq, mul_eq_zero]
          constructor
          · rintro (hax | hby)
            · left
              have := iha2.mp hax
              rw [hva] at this
              exact Option.some.inj this
            · right
              have := ihb2.mp hby
              rw [hvb] at this
              exact Option.some.inj this
          · rintro (hx0 | hy0)
            · left; exact iha2.mpr (by rw [hva, hx0])
            · right; exact ihb2.mpr (by rw [hvb, hy0])

theorem main : H1 → H2 → type_of% @OMA.S_mo_145299.main := by
  intro h1 h2
  obtain ⟨isOne, hTM1, hone⟩ := h1
  exact ⟨isValidFrom isOne, h2 isOne hTM1, fun e => (isValidAndZero_spec isOne hone e).1⟩

end OMA.R_mo_145299_R1
