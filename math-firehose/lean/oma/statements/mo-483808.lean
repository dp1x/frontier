import Mathlib

/-!
# Harmonic representatives of the identity from a closed hyperbolic manifold

Source: https://mathoverflow.net/questions/483808 (Jialong Deng)
Credit: @destroy314

Use an oriented atlas of hyperbolic charts into the Poincaré ball. Every oriented
hyperbolic manifold admits such an atlas. Both metrics are on the same smooth
manifold. The curvature restriction is on the source alone. Harmonicity is the
vanishing of the tension field, written below in coordinates.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_483808

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

def axis (i : Fin n) : E n := EuclideanSpace.single i 1

def D (i : Fin n) (u : E n → ℝ) (z : E n) : ℝ :=
  fderiv ℝ u z (axis i)

/-- Christoffel symbol Γᵏᵢⱼ of a metric in one chart. -/
def Γ (a : E n → Mat n) (k i j : Fin n) (z : E n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, (a z)⁻¹ k l *
    (D i (fun y => a y j l) z + D j (fun y => a y i l) z - D l (fun y => a y i j) z)

/-- The k-th component of the trace, with respect to h, of the covariant
derivative of dF. The last Christoffel symbol uses the target metric at F(z). -/
def tension (h g : E n → Mat n) (F : E n → E n) (z : E n) (k : Fin n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (h z)⁻¹ i j *
    (D i (D j (fun y => F y k)) z -
      (∑ l : Fin n, Γ h l i j z * D l (fun y => F y k) z) +
      (∑ a : Fin n, ∑ b : Fin n, Γ g k a b (F z) *
        D i (fun y => F y a) z * D j (fun y => F y b) z))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (E n) X] [IsManifold (𝓡 n) ∞ X]

abbrev SmoothMetric (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (E n) X]
    [IsManifold (𝓡 n) ∞ X] :=
  Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (E n) (TangentSpace (𝓡 n) : X → Type)

/-- Pull the metric back by the inverse chart. Only points of its domain are used. -/
def metricInChart (g : SmoothMetric n X) (p : X) (z : E n) : Mat n :=
  let e := (chartAt (E n) p).symm
  let de := mfderiv (𝓡 n) (𝓡 n) e z
  fun i j => g.inner (e z) (de (axis i)) (de (axis j))

/-- The hyperbolic metric is 4 times the Euclidean metric divided by
(1 - ‖z‖²)². The transition maps preserve orientation on their overlaps. -/
def OrientedBallAtlas (h : SmoothMetric n X) : Prop :=
  (∀ p : X, ∀ z ∈ (chartAt (E n) p).target,
    ‖z‖ < 1 ∧ metricInChart h p z =
      ((4 : ℝ) / (1 - ‖z‖ ^ 2) ^ 2) • (1 : Mat n)) ∧
  ∀ p q : X, ∀ z ∈ (chartAt (E n) p).target,
    (chartAt (E n) p).symm z ∈ (chartAt (E n) q).source →
      0 < LinearMap.det (fderiv ℝ
        (fun y => chartAt (E n) q ((chartAt (E n) p).symm y)) z).toLinearMap

def IsHarmonic (h g : SmoothMetric n X) (f : C(X, X)) : Prop :=
  ContMDiff (𝓡 n) (𝓡 n) ∞ f ∧
    ∀ (p : X) (k : Fin n),
      tension (metricInChart h p) (metricInChart g (f p))
        (fun z => chartAt (E n) (f p) (f ((chartAt (E n) p).symm z)))
        (chartAt (E n) p p) k = 0

theorem main :
    ∀ (m : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (E m) M] [IsManifold (𝓡 m) ∞ M]
      (h g : SmoothMetric m M), OrientedBallAtlas h →
      ∃ f : C(M, M), ContinuousMap.Homotopic (ContinuousMap.id M) f ∧ IsHarmonic h g f := by
  sorry

end

end OMA.S_mo_483808
