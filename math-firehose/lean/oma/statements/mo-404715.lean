import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Existence of a geodesically complete Lorentzian metric

Adam Chalumeau, MathOverflow 404715
https://mathoverflow.net/questions/404715

The question asks whether a smooth manifold that admits a Lorentzian metric also admits a
geodesically complete one. For connected manifolds without boundary, the existence hypothesis
is equivalent to the source's condition of noncompactness or compactness with Euler
characteristic zero.

The metric is encoded by its quadratic energy on the tangent bundle. Polarization recovers the
symmetric bilinear form. Its signature is specified fiberwise by a negative vector and a
positive-definite orthogonal complement. Geodesics are the stationary curves of the energy for
fixed-endpoint variations, and completeness means existence on ℝ for every initial velocity.

Formalized by Codex for Alienchisel.
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_404715

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A smooth metric of index one, represented by its diagonal quadratic form. -/
structure LorentzMetric where
  quadratic : TangentBundle 𝓘(ℝ, E) M → ℝ
  smooth : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, ℝ) ∞ quadratic
  signature : ∀ x : M,
    ∃ B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ,
      (∀ u v, B u v = B v u) ∧
      (∀ v, quadratic ⟨x, v⟩ = B v v) ∧
      ∃ t, B t t < 0 ∧ ∀ v, v ≠ 0 → B t v = 0 → 0 < B v v

variable {E M}

/-- The point of the tangent bundle defined by the curve's position and velocity. -/
noncomputable def velocity (γ : ℝ → M) (t : ℝ) : TangentBundle 𝓘(ℝ, E) M :=
  ⟨γ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)⟩

/-- The energy is stationary on each compact interval under smooth fixed-endpoint variations. -/
def IsGeodesic (g : LorentzMetric E M) (γ : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ ∧
    ∀ a b : ℝ, a < b →
      ∀ V : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ V →
        (∀ t, V (0, t) = γ t) →
        (∀ s, V (s, a) = γ a ∧ V (s, b) = γ b) →
        HasDerivAt
          (fun s : ℝ ↦ ∫ t in a..b, g.quadratic (velocity (fun u ↦ V (s, u)) t)) 0 0

/-- Every initial point and tangent vector have a geodesic defined on the whole real line. -/
def GeodesicallyComplete (g : LorentzMetric E M) : Prop :=
  ∀ v : TangentBundle 𝓘(ℝ, E) M, ∃ γ : ℝ → M, IsGeodesic g γ ∧ velocity γ 0 = v

theorem main : ∀ [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M], Nonempty (LorentzMetric E M) →
      ∃ g : LorentzMetric E M, GeodesicallyComplete g := by
  sorry

end OMA.S_mo_404715
