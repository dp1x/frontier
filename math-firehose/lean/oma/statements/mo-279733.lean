import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A smooth exhaustion of the closure does not give local Neumann heat kernel bounds

Source: https://mathoverflow.net/questions/279733
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

A connected dense slit domain in three dimensions has the usual closed
ball exhaustion of its closure. The thin openings of shrinking rooms
make its Neumann kernel essentially unbounded on one bounded patch
at time one. The variational resolvent identifies the semigroup for
the form with domain H¹ and energy one half the squared gradient norm.
-/

namespace OMA.S_mo_279733

open MeasureTheory
open scoped ContDiff InnerProductSpace

noncomputable section

abbrev Point := EuclideanSpace ℝ (Fin 3)

abbrev L2 (D : Set Point) := Lp ℝ 2 (volume.restrict D)

def weakGradient (D : Set Point) (u : L2 D) (g : Point → Point) : Prop :=
  MemLp g 2 (volume.restrict D) ∧
    ∀ (φ : Point → ℝ) (v : Point), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ D →
      (∫ x in D, u x * fderiv ℝ φ x v) = -(∫ x in D, ⟪g x, v⟫_ℝ * φ x)

def neumannHeatKernel (D : Set Point) (T : ℝ → L2 D →L[ℝ] L2 D)
    (p : ℝ → Point → Point → ℝ) : Prop :=
  (∀ f : L2 D, T 0 f = f ∧ ContinuousOn (fun t => T t f) (Set.Ici 0)) ∧
  (∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ 1) ∧
  (∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → ∀ f : L2 D, T (s + t) f = T s (T t f)) ∧
  (∀ f : L2 D,
    let u := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • T t f
    ∃ g : Point → Point, weakGradient D u g ∧
      ∀ (v : L2 D) (h : Point → Point), weakGradient D v h →
        ⟪u, v⟫_ℝ + (1 / 2 : ℝ) * (∫ x in D, ⟪g x, h x⟫_ℝ) = ⟪f, v⟫_ℝ) ∧
  (∀ t : ℝ, 0 < t → Measurable (Function.uncurry (p t)) ∧
    (∀ᵐ xy ∂((volume.restrict D).prod (volume.restrict D)), 0 ≤ p t xy.1 xy.2) ∧
    ∀ f : L2 D, ∀ᵐ x ∂(volume.restrict D),
      IntegrableOn (fun y => p t x y * f y) D ∧
      T t f x = ∫ y in D, p t x y * f y)

theorem main :
    ∃ (D : Set Point) (T : ℝ → L2 D →L[ℝ] L2 D) (p : ℝ → Point → Point → ℝ),
      IsOpen D ∧ IsConnected D ∧ Dense D ∧ neumannHeatKernel D T p ∧
      ∀ C : ℝ, 0 < C →
        ¬ (∀ᵐ xy ∂((volume.restrict (D ∩ Metric.closedBall 0 2)).prod
            (volume.restrict (D ∩ Metric.closedBall 0 2))), p 1 xy.1 xy.2 ≤ C) := by
  sorry

end

end OMA.S_mo_279733
