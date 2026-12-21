import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Negative holomorphic sectional curvature on a Kähler manifold

Source: https://mathoverflow.net/questions/377751/metric-of-negative-holomorphic-sectional-curvature
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

For a Hermitian metric the holomorphic sectional curvature is that of the
Chern connection. In a holomorphic chart its sign is the sign of the
curvature tensor evaluated on a nonzero vector and its conjugate twice,
since the denominator is the square of the vector's positive squared norm.
For the standard local formula see arXiv:2610.08111, equations (2.1)–(2.2).
-/

namespace OMA.S_mo_377751

open Bundle Manifold
open scoped BigOperators ContDiff Manifold

universe u

noncomputable section

abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev realModel (n : ℕ) := modelWithCornersSelf ℝ (Coordinates n)
abbrev complexModel (n : ℕ) := modelWithCornersSelf ℂ (Coordinates n)

abbrev Coefficients (n : ℕ) := Coordinates n → Matrix (Fin n) (Fin n) ℂ

def holomorphicDerivative {n : ℕ} (i : Fin n) (f : Coordinates n → ℂ)
    (z : Coordinates n) : ℂ :=
  let D := fderiv ℝ f z
  (D (EuclideanSpace.single i 1) - Complex.I * D (EuclideanSpace.single i Complex.I)) / 2

def antiholomorphicDerivative {n : ℕ} (i : Fin n) (f : Coordinates n → ℂ)
    (z : Coordinates n) : ℂ :=
  let D := fderiv ℝ f z
  (D (EuclideanSpace.single i 1) + Complex.I * D (EuclideanSpace.single i Complex.I)) / 2

/-- The Chern curvature component with holomorphic indices i, k and antiholomorphic indices j, l. -/
def chernCurvature {n : ℕ} (G : Coefficients n) (z : Coordinates n)
    (i j k l : Fin n) : ℂ :=
  -antiholomorphicDerivative j (holomorphicDerivative i (fun y => G y k l)) z +
    ∑ q : Fin n, ∑ p : Fin n,
      holomorphicDerivative i (fun y => G y k q) z * ((G z)⁻¹) q p *
        antiholomorphicDerivative j (fun y => G y p l) z

section

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
  [IsManifold (realModel n) ∞ X]

abbrev SmoothMetric :=
  ContMDiffRiemannianMetric (realModel n) ∞ (Coordinates n)
    (TangentSpace (realModel n) (M := X))

def metricInChart (g : SmoothMetric (n := n) (X := X)) (p : X)
    (z a b : Coordinates n) : ℝ :=
  let inv := (chartAt (Coordinates n) p).symm
  let D := mfderiv (realModel n) (realModel n) inv z
  g.inner (inv z) (D a) (D b)

def IsHermitian (g : SmoothMetric (n := n) (X := X)) : Prop :=
  ∀ (p : X) (z : Coordinates n), z ∈ (chartAt (Coordinates n) p).target →
    ∀ a b : Coordinates n,
      metricInChart g p z (Complex.I • a) (Complex.I • b) = metricInChart g p z a b

/-- The Hermitian coefficients, complex-linear in the first vector. -/
def hermitianCoefficients (g : SmoothMetric (n := n) (X := X)) (p : X) :
    Coefficients n :=
  fun z i j =>
    let a := EuclideanSpace.single i (1 : ℂ)
    let b := EuclideanSpace.single j (1 : ℂ)
    (metricInChart g p z a b : ℂ) -
      Complex.I * (metricInChart g p z (Complex.I • a) b : ℂ)

def IsKahler (g : SmoothMetric (n := n) (X := X)) : Prop :=
  IsHermitian g ∧ ∀ (p : X) (z : Coordinates n),
    z ∈ (chartAt (Coordinates n) p).target →
    ∀ i j k : Fin n,
      holomorphicDerivative i (fun y => hermitianCoefficients g p y j k) z =
        holomorphicDerivative j (fun y => hermitianCoefficients g p y i k) z

def HasNegativeHolomorphicSectionalCurvature (g : SmoothMetric (n := n) (X := X)) : Prop :=
  ∀ (p : X) (z : Coordinates n), z ∈ (chartAt (Coordinates n) p).target →
    ∀ v : Coordinates n, v ≠ 0 →
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        chernCurvature (hermitianCoefficients g p) z i j k l *
          v i * star (v j) * v k * star (v l)).re < 0

end

theorem main :
    ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace (Coordinates n) X] [IsManifold (complexModel n) ω X]
      [IsManifold (realModel n) ∞ X],
      (∃ g : SmoothMetric (n := n) (X := X), IsKahler g) →
      (∃ h : SmoothMetric (n := n) (X := X),
        IsHermitian h ∧ HasNegativeHolomorphicSectionalCurvature h) →
      ∃ g : SmoothMetric (n := n) (X := X),
        IsKahler g ∧ HasNegativeHolomorphicSectionalCurvature g := by
  sorry

end

end OMA.S_mo_377751
