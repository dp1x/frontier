import Mathlib.Computability.Partrec
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Deciding whether a genus-two equation has an integer point

MathOverflow 406231 asks for a single decision algorithm for integral points
on all genus-two plane equations over the integers. We take genus to mean
the geometric genus of the smooth projective model of a geometrically
integral curve.

Over the algebraic closure of ℚ, a genus-two function field is the function
field of a model y² = p(x), where p is squarefree of degree five or six.
We use this birational characterization only for the genus condition.
Integral points are tested on the original equation in its given coordinates.
The algorithm must terminate on every input satisfying the genus condition.

https://mathoverflow.net/questions/406231/hilbert-10th-problem-for-genus-2-equations
https://arxiv.org/abs/1109.6070
https://klein.mit.edu/~poonen/papers/ants2.pdf

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_406231

abbrev EquationCode := List (ℕ × ℕ × ℤ)

noncomputable def equation : EquationCode → MvPolynomial (Fin 2) ℤ
  | [] => 0
  | (i, j, c) :: terms =>
    MvPolynomial.C c * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j + equation terms

abbrev Qbar := AlgebraicClosure ℚ

abbrev PlanePolynomial := MvPolynomial (Fin 2) Qbar

abbrev FunctionField (f : PlanePolynomial) :=
  FractionRing (PlanePolynomial ⧸ Ideal.span ({f} : Set PlanePolynomial))

noncomputable def hyperellipticEquation (p : Polynomial Qbar) : PlanePolynomial :=
  MvPolynomial.X 1 ^ 2 - p.eval₂ MvPolynomial.C (MvPolynomial.X 0)

def HasGeometricGenusTwo (f : MvPolynomial (Fin 2) ℤ) : Prop :=
  let g := MvPolynomial.map (Int.castRingHom Qbar) f
  Irreducible g ∧
    ∃ p : Polynomial Qbar, Squarefree p ∧ (p.natDegree = 5 ∨ p.natDegree = 6) ∧
      Nonempty (FunctionField g ≃ₐ[Qbar] FunctionField (hyperellipticEquation p))

def HasIntegerPoint (f : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∃ x y : ℤ, MvPolynomial.eval (fun i => if i = 0 then x else y) f = 0

theorem main :
    ∃ decideEquation : EquationCode → Part Bool, Partrec decideEquation ∧
      ∀ code, HasGeometricGenusTwo (equation code) →
        (decideEquation code).Dom ∧ (true ∈ decideEquation code ↔ HasIntegerPoint (equation code)) := by
  sorry

end OMA.S_mo_406231
