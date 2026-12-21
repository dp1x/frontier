import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# A non-Kähler manifold with unique complex and symplectic structures

Source: https://mathoverflow.net/questions/335980/a-non-kaehler-manifold-complex-and-symplectic-in-exactly-one-way
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The non-Kähler condition means that no pair of representatives gives a Kähler
structure. Two symplectic forms are equivalent if a diffeomorphism pulls one
back to a positive constant multiple of the other.
-/

namespace OMA.S_mo_335980

open Bundle Manifold
open scoped ContDiff Manifold

universe u

noncomputable section

abbrev Coordinates (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev realModel (d : ℕ) := modelWithCornersSelf ℝ (Coordinates d)
abbrev complexModel (d : ℕ) := modelWithCornersSelf ℂ (Coordinates d)

variable {d : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (Coordinates d) X] [IsManifold (realModel d) ∞ X]

structure ComplexStructure (d : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] where
  charts : ChartedSpace (Coordinates d) X
  integrable : letI := charts; IsManifold (complexModel d) ω X
  smooth : ∀ e ∈ charts.atlas,
    ContMDiffOn (realModel d) (realModel d) ∞ e e.source ∧
      ContMDiffOn (realModel d) (realModel d) ∞ e.symm e.target

abbrev Tangent (d : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] (x : X) := TangentSpace (realModel d) x

def complexAction (J : ComplexStructure d X) (x : X) (a : Tangent d X x) : Tangent d X x :=
  let e := J.charts.chartAt x
  let D := mfderiv (realModel d) (realModel d) e x
  let Dinv := mfderiv (realModel d) (realModel d) e.symm (e x)
  Dinv (Complex.I • (show Coordinates d from D a))

abbrev TwoForm (d : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] :=
  (x : X) → Tangent d X x →L[ℝ] Tangent d X x →L[ℝ] ℝ

def inChart (w : TwoForm d X) (p : X) (z a b : Coordinates d) : ℝ :=
  let inv := (chartAt (Coordinates d) p).symm
  let D := mfderiv (realModel d) (realModel d) inv z
  w (inv z) (D a) (D b)

/-- Closedness is the vanishing cyclic derivative on constant coordinate
vectors. The other clauses express alternation, nondegeneracy and smoothness. -/
def IsSymplectic (w : TwoForm d X) : Prop :=
  (∀ x a, w x a a = 0) ∧
  (∀ x a, (∀ b, w x a b = 0) → a = 0) ∧
  (∀ (p : X) (a b : Coordinates d),
    ContDiffOn ℝ ∞ (fun z => inChart w p z a b) (chartAt (Coordinates d) p).target) ∧
  ∀ (p : X) (z : Coordinates d), z ∈ (chartAt (Coordinates d) p).target →
    ∀ a b c : Coordinates d,
      fderiv ℝ (fun y => inChart w p y b c) z a +
        fderiv ℝ (fun y => inChart w p y c a) z b +
        fderiv ℝ (fun y => inChart w p y a b) z c = 0

def Compatible (J : ComplexStructure d X) (w : TwoForm d X) : Prop :=
  (∀ x a b, w x (complexAction J x a) (complexAction J x b) = w x a b) ∧
  ∀ x a, a ≠ 0 → 0 < w x a (complexAction J x a)

/-- The derivative of the smooth diffeomorphism is complex-linear in the two
complex structures. This is the Cauchy–Riemann condition for biholomorphism. -/
def Biholomorphic (J K : ComplexStructure d X) : Prop :=
  ∃ f : X ≃ₘ⟮realModel d, realModel d⟯ X,
    ∀ x a,
      let D := mfderiv (realModel d) (realModel d) f x
      D (complexAction J x a) = complexAction K (f x) (D a)

def SymplecticEquivalent (w v : TwoForm d X) : Prop :=
  ∃ (f : X ≃ₘ⟮realModel d, realModel d⟯ X) (c : ℝ), 0 < c ∧
    ∀ x a b,
      let D := mfderiv (realModel d) (realModel d) f x
      v (f x) (D a) (D b) = c * w x a b

theorem main :
    ∃ (d : ℕ) (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : CompactSpace X) (_ : ConnectedSpace X) (_ : ChartedSpace (Coordinates d) X)
      (_ : IsManifold (realModel d) ∞ X) (J : ComplexStructure d X) (w : TwoForm d X),
      IsSymplectic w ∧
      (∀ K : ComplexStructure d X, Biholomorphic J K) ∧
      (∀ v : TwoForm d X, IsSymplectic v → SymplecticEquivalent w v) ∧
      (∀ (K : ComplexStructure d X) (v : TwoForm d X), IsSymplectic v → ¬ Compatible K v) := by
  sorry

end

end OMA.S_mo_335980
