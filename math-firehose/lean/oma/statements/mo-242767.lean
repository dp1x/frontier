import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension of a Fourier divergence set in a Sobolev space

Rob F, MathOverflow 242767
https://mathoverflow.net/questions/242767

For period-one Fourier series and 0 < s < 1/2, the classical capacity
bounds give Hausdorff dimension at most 1 - 2s for the points where
symmetric partial sums fail to converge. See Zygmund, Trigonometric
Series, Vol. II, “Capacity of sets and convergence of Fourier series”.

The hypothesis is the weighted square-summability of the Fourier
coefficients defining the periodic Sobolev space H^s. The divergence
set concerns existence of a pointwise limit of the partial sums, which
is independent of the representative of the Sobolev function.

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_242767

open Filter
open scoped BigOperators ENNReal Topology

/-- The Fourier partial sum over integer frequencies from -N to N. -/
noncomputable def partialSum (a : ℤ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a k * fourier k (x : AddCircle (1 : ℝ))

def divergenceSet (a : ℤ → ℂ) : Set ℝ :=
  {x | x ∈ Set.Icc 0 1 ∧
    ¬ ∃ z : ℂ, Tendsto (fun N => partialSum a N x) atTop (𝓝 z)}

theorem main : ∀ (s : ℝ) (a : ℤ → ℂ), 0 < s → s < 1 / 2 →
    Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ s * ‖a k‖ ^ 2) →
    dimH (divergenceSet a) ≤ ENNReal.ofReal (1 - 2 * s) := by
  sorry

end OMA.S_mo_242767
