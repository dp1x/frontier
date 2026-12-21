import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Approximation numbers of multiplication by a square-root potential

Source: https://mathoverflow.net/questions/354170
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The source norm is the usual inhomogeneous H¹ norm. The potential
belongs to Lᵖ for a finite p at least d/2. The limit is allowed to be
infinite when only a larger such p is available and V is not in L^{d/2}.
A ball uses the unrestricted H¹ domain as in the question.
-/

namespace OMA.S_mo_354170

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev SobolevRep (d : ℕ) := (Space d → ℝ) × (Space d → Space d)

def HasWeakGradient {d : ℕ} (Ω : Set (Space d)) (u : SobolevRep d) : Prop :=
  MemLp u.1 2 (volume.restrict Ω) ∧ MemLp u.2 2 (volume.restrict Ω) ∧
    ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i : Fin d,
        (∫ x in Ω, u.1 x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
          -(∫ x in Ω, u.2 x i * φ x)

def sobolevNorm {d : ℕ} (Ω : Set (Space d)) (u : SobolevRep d) : ℝ :=
  Real.sqrt ((lpNorm u.1 2 (volume.restrict Ω)) ^ 2 +
    (lpNorm u.2 2 (volume.restrict Ω)) ^ 2)

def multiply {d : ℕ} (V : Space d → ℝ) (u : SobolevRep d) (x : Space d) : ℝ :=
  Real.sqrt (V x) * u.1 x

def boundedOnSobolev {d : ℕ} (Ω : Set (Space d)) (L : SobolevRep d →ₗ[ℝ] ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u, HasWeakGradient Ω u → |L u| ≤ C * sobolevNorm Ω u

/-- A rank below k is represented by fewer than k output functions and
bounded linear coefficient functionals on the weak Sobolev domain. -/
def approximationNumber {d : ℕ} (Ω : Set (Space d)) (V : Space d → ℝ)
    (k : ℕ) : ℝ :=
  sInf {a : ℝ | 0 ≤ a ∧ ∃ (r : ℕ), r < k ∧
    ∃ (v : Fin r → Space d → ℝ) (L : Fin r → SobolevRep d →ₗ[ℝ] ℝ),
      (∀ i, MemLp (v i) 2 (volume.restrict Ω) ∧ boundedOnSobolev Ω (L i)) ∧
      ∀ u, HasWeakGradient Ω u →
        lpNorm (fun x => multiply V u x - ∑ i, L i u * v i x)
          2 (volume.restrict Ω) ≤ a * sobolevNorm Ω u}

def weylCoefficient {d : ℕ} (Ω : Set (Space d)) (V : Space d → ℝ) : ℝ≥0∞ :=
  ((volume (Metric.ball (0 : Space d) 1) /
      ENNReal.ofReal ((2 * Real.pi) ^ d)) *
      (∫⁻ x in Ω, ENNReal.ofReal ((V x) ^ ((d : ℝ) / 2)))) ^ (1 / (d : ℝ))

theorem main :
    ∀ (d : ℕ), 3 ≤ d →
      ∀ (Ω : Set (Space d)) (V : Space d → ℝ) (p : ℝ),
        (Ω = univ ∨ ∃ (x : Space d) (r : ℝ), 0 < r ∧ Ω = Metric.ball x r) →
        (d : ℝ) / 2 ≤ p → (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ V x) →
        MemLp V (ENNReal.ofReal p) (volume.restrict Ω) →
        (∀ u, HasWeakGradient Ω u → MemLp (multiply V u) 2 (volume.restrict Ω)) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ u, HasWeakGradient Ω u →
          lpNorm (multiply V u) 2 (volume.restrict Ω) ≤ C * sobolevNorm Ω u) ∧
        Tendsto (fun k : ℕ => approximationNumber Ω V (k + 1)) atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ => ENNReal.ofReal
          (((k : ℝ) + 1) ^ (1 / (d : ℝ)) * approximationNumber Ω V (k + 1)))
          atTop (𝓝 (weylCoefficient Ω V)) := by
  sorry

end

end OMA.S_mo_354170
