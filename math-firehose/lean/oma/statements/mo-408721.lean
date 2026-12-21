import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Compact three-manifolds whose complete minimal surfaces are closed

Source: https://mathoverflow.net/questions/408721/3-manifolds-with-all-minimal-surfaces-closed
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The ambient manifold and the minimal surfaces are connected and have no boundary.
A minimal immersion is an isometric immersion with zero tension field
(Eells–Sampson, Harmonic Mappings of Riemannian Manifolds, §2D).
Completeness uses the induced metric. Closedness means compactness of the
surface, which for an embedding into the compact ambient manifold is
equivalent to having closed image.

The two diffeomorphism types are expressed by a smooth surjective local
diffeomorphism from the standard three-sphere. Its fibres are singletons
in the sphere case and antipodal pairs in the real projective case.
-/

namespace OMA.S_mo_408721

open Bundle Manifold
open scoped BigOperators ContDiff Manifold

universe u v

noncomputable section

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SmoothMetric (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M] :=
  ContMDiffRiemannianMetric (𝓡 n) ∞ (Coordinates n)
    (fun x : M => TangentSpace (𝓡 n) x)

abbrev Coefficients (n : ℕ) := Coordinates n → Matrix (Fin n) (Fin n) ℝ

def chartMetric {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric n M) (p : M) : Coefficients n :=
  fun z =>
    let inv := (chartAt (Coordinates n) p).symm
    let D := mfderiv (𝓡 n) (𝓡 n) inv z
    fun i j => g.inner (inv z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

def coordinateDerivative {n : ℕ} (i : Fin n) (f : Coordinates n → ℝ) (z : Coordinates n) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i 1)

def christoffel {n : ℕ} (G : Coefficients n) (z : Coordinates n) (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((G z)⁻¹) a b *
    (coordinateDerivative i (fun y => G y j b) z + coordinateDerivative j (fun y => G y i b) z -
      coordinateDerivative b (fun y => G y i j) z)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates 3) M]
  [IsManifold (𝓡 3) ∞ M]

def IsMinimalImmersion (g : SmoothMetric 3 M) {N : Type v} [TopologicalSpace N]
    [ChartedSpace (Coordinates 2) N] [IsManifold (𝓡 2) ∞ N]
    (h : SmoothMetric 2 N) (f : N → M) : Prop :=
  ContMDiff (𝓡 2) (𝓡 3) ∞ f ∧
  (∀ (p : N) (v w : TangentSpace (𝓡 2) p),
    let D := mfderiv (𝓡 2) (𝓡 3) f p
    h.inner p v w = g.inner (f p) (D v) (D w)) ∧
  ∀ (p : N) (a : Fin 3),
    let U := chartAt (Coordinates 2) p
    let V := chartAt (Coordinates 3) (f p)
    let z := U p
    let F := fun y : Coordinates 2 => V (f (U.symm y))
    let H := chartMetric h p
    let G := chartMetric g (f p)
    ∑ i : Fin 2, ∑ j : Fin 2, ((H z)⁻¹) i j *
      (coordinateDerivative i (coordinateDerivative j (fun y => F y a)) z -
        (∑ k : Fin 2, christoffel H z k i j * coordinateDerivative k (fun y => F y a) z) +
        ∑ b : Fin 3, ∑ c : Fin 3, christoffel G (F z) a b c *
          coordinateDerivative i (fun y => F y b) z * coordinateDerivative j (fun y => F y c) z) = 0

def IsCompleteSurface {N : Type v} [TopologicalSpace N] [T3Space N]
    [ChartedSpace (Coordinates 2) N] [IsManifold (𝓡 2) ∞ N]
    (h : SmoothMetric 2 N) : Prop :=
  letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 2) x) := ⟨h.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Coordinates 2) (fun x : N => TangentSpace (𝓡 2) x) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  letI : EMetricSpace N := EMetricSpace.ofRiemannianMetric (𝓡 2) N
  CompleteSpace N

def AllCompleteMinimalSurfacesCompact (g : SmoothMetric 3 M) (embeddedOnly : Bool) : Prop :=
  ∀ (N : Type v) [TopologicalSpace N] [T3Space N] [SecondCountableTopology N] [ConnectedSpace N]
    [ChartedSpace (Coordinates 2) N] [IsManifold (𝓡 2) ∞ N]
    (h : SmoothMetric 2 N) (f : N → M),
    IsCompleteSurface h → IsMinimalImmersion g h f →
    (embeddedOnly = true → IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) →
    CompactSpace N

abbrev Sphere := Metric.sphere (0 : Coordinates 4) 1

local instance : Fact (Module.finrank ℝ (Coordinates 4) = 3 + 1) :=
  ⟨by simp [Coordinates]⟩

def IsSphereOrRealProjective (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates 3) M] [IsManifold (𝓡 3) ∞ M] : Prop :=
  ∃ q : Sphere → M, ContMDiff (𝓡 3) (𝓡 3) ∞ q ∧ Function.Surjective q ∧
    (∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) q x)) ∧
    (Function.Injective q ∨ ∀ x y : Sphere,
      q x = q y ↔ y = x ∨ (y : Coordinates 4) = -(x : Coordinates 4))

theorem main :
    ∀ (M : Type u) [TopologicalSpace M] [T3Space M] [CompactSpace M]
      [ConnectedSpace M] [ChartedSpace (Coordinates 3) M] [IsManifold (𝓡 3) ∞ M]
      (g : SmoothMetric 3 M),
      (AllCompleteMinimalSurfacesCompact.{u, v} g true → IsSphereOrRealProjective M) ∧
      (AllCompleteMinimalSurfacesCompact.{u, v} g false → IsSphereOrRealProjective M) := by
  sorry

end

end OMA.S_mo_408721
