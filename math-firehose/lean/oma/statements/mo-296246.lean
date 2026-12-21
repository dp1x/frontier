import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.End

/-!
# Does Thompson's group V have the approximation property?

MathOverflow 296246 asks for the Haagerup–Kraus approximation property
of Thompson's group V, viewed as a discrete group.

We use the action on infinite binary strings. A prefix replacement maps
the cylinders of one finite partition to those of another, keeping the
infinite tails unchanged. These permutations form Thompson's group V.

The Herz–Schur unit ball is described by contraction on finite matrix
corners. The predual Q(G) is the norm closure of finite linear
combinations of point evaluations, with approximation uniform on this
unit ball. Testing finitely many such functionals at a time states
exactly that the constant function 1 is in the weak-star closure of
the finitely supported multipliers.

https://mathoverflow.net/questions/296246/does-thompsons-group-v-have-property-ap
https://doi.org/10.1090/S0002-9947-1994-1220905-3
https://doi.org/10.1016/j.jfa.2017.01.003

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_296246

open scoped BigOperators

abbrev BinaryStream := ℕ → Bool

def prepend (word : List Bool) (tail : BinaryStream) : BinaryStream :=
  fun j => (word[j]?).getD (tail (j - word.length))

/-- Each stream lies in exactly one of the listed cylinders. -/
def IsCylinderPartition {n : ℕ} (word : Fin n → List Bool) : Prop :=
  ∀ x : BinaryStream, ∃! i : Fin n, ∃ y : BinaryStream, x = prepend (word i) y

def IsPrefixReplacement (g : Equiv.Perm BinaryStream) : Prop :=
  ∃ (n : ℕ) (source target : Fin n → List Bool),
    IsCylinderPartition source ∧ IsCylinderPartition target ∧
    ∀ i y, g (prepend (source i) y) = prepend (target i) y

/-- The subgroup of Cantor-space permutations given by finite prefix replacements. -/
def thompsonV : Subgroup (Equiv.Perm BinaryStream) :=
  Subgroup.closure {g | IsPrefixReplacement g}

noncomputable def squaredNorm {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  ∑ i, ‖x i‖ ^ 2

def MatrixNormLE {n : ℕ} (A : Fin n → Fin n → ℂ) (r : ℝ) : Prop :=
  ∀ x : Fin n → ℂ, squaredNorm (fun i => ∑ j, A i j * x j) ≤ r ^ 2 * squaredNorm x

/-- Uniform bound on the Schur multipliers of all finite corners of the kernel. -/
def SchurNormLE {G : Type} [Group G] (φ : G → ℂ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ (n : ℕ) (g : Fin n → G) (A : Fin n → Fin n → ℂ) (r : ℝ),
    0 ≤ r → MatrixNormLE A r →
    MatrixNormLE (fun i j => φ (g i * (g j)⁻¹) * A i j) (c * r)

/-- Linear functionals whose restrictions to B₂(G) lie in Q(G). -/
def IsPredual {G : Type} [Group G] (L : (G → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (support : Finset G) (weight : G → ℂ),
    ∀ φ : G → ℂ, SchurNormLE φ 1 →
      ‖L φ - ∑ g ∈ support, weight g * φ g‖ ≤ ε

/-- Weak-star approximation of 1 by finitely supported Herz–Schur multipliers. -/
def HasApproximationProperty (G : Type) [Group G] : Prop :=
  ∀ (n : ℕ) (test : Fin n → ((G → ℂ) →ₗ[ℂ] ℂ)),
    (∀ i, IsPredual (test i)) → ∀ ε : ℝ, 0 < ε →
    ∃ φ : G → ℂ, {g | φ g ≠ 0}.Finite ∧ (∃ c : ℝ, SchurNormLE φ c) ∧
      ∀ i, ‖test i φ - test i (fun _ => 1)‖ < ε

theorem main : HasApproximationProperty ↥thompsonV := by
  sorry

end OMA.S_mo_296246
