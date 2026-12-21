import Mathlib

/-!
# Hausdorff dimension of the discontinuities of a Fourier primitive

MathOverflow question 468469 by fwd
https://mathoverflow.net/questions/468469

This is the dimension estimate asked for in the setting of Bourgain's
uniqueness theorem for multiple trigonometric series
(https://academic.oup.com/imrn/article/1996/3/93/782876) in dimension at
least two. We model the torus
as a finite product of unit additive circles. Scaling the original
angular coordinates by 1/(2π) gives the product of the one-dimensional
Fourier characters. The product metric gives the usual Hausdorff
dimension because it is bi-Lipschitz equivalent to the Euclidean product
metric in finite dimension. The measure is product Haar probability.

The cutoff indexes the squared Euclidean norm of an integer frequency.
It uses a finite box containing every frequency below the cutoff and on
its boundary. Since squared norms are integral, these cutoffs give
the same spherical limits as real radii. The shell-energy limit, the
spherical convergence to zero, and both pointwise and L² convergence
of the primitive are the assumptions in the question. We omit the
zero frequency from the primitive. Discontinuity refers to the actual
pointwise limit at each point, using `ContinuousAt`.
-/

namespace OMA.S_mo_468469

open Filter MeasureTheory
open scoped Topology ENNReal

abbrev Torus (d : ℕ) := Fin d → UnitAddCircle
abbrev Frequency (d : ℕ) := Fin d → ℤ

def normSquared {d : ℕ} (ξ : Frequency d) : ℕ :=
  ∑ j : Fin d, (ξ j).natAbs ^ 2

def frequencyBox (d R : ℕ) : Finset (Frequency d) :=
  Finset.univ.image (fun v : Fin d → Fin (2 * R + 1) =>
    fun j => ((v j).val : ℤ) - (R : ℤ))

noncomputable def character {d : ℕ} (ξ : Frequency d) (x : Torus d) : ℂ :=
  ∏ j : Fin d, fourier (ξ j) (x j)

noncomputable def seriesPartial {d : ℕ} (a : Frequency d → ℂ) (R : ℕ)
    (x : Torus d) : ℂ :=
  ∑ ξ ∈ (frequencyBox d R).filter (fun ξ => normSquared ξ < R), a ξ * character ξ x

noncomputable def shellEnergy {d : ℕ} (a : Frequency d → ℂ) (R : ℕ) : ℝ :=
  ∑ ξ ∈ (frequencyBox d R).filter (fun ξ => normSquared ξ = R), ‖a ξ‖ ^ 2

noncomputable def primitivePartial {d : ℕ} (a : Frequency d → ℂ) (R : ℕ)
    (x : Torus d) : ℂ :=
  ∑ ξ ∈ (frequencyBox d R).filter (fun ξ => 0 < normSquared ξ ∧ normSquared ξ < R),
    (a ξ / (normSquared ξ : ℂ)) * character ξ x

theorem main :
    ∀ (d : ℕ), 2 ≤ d → ∀ (a : Frequency d → ℂ) (F : Torus d → ℂ),
      (∀ x, Tendsto (fun R => seriesPartial a R x) atTop (𝓝 0)) →
      Tendsto (shellEnergy a) atTop (𝓝 0) →
      (∀ x, Tendsto (fun R => primitivePartial a R x) atTop (𝓝 (F x))) →
      MemLp F 2 volume →
      Tendsto (fun R => eLpNorm (fun x => primitivePartial a R x - F x) 2 volume)
        atTop (𝓝 0) →
      dimH {x | ¬ ContinuousAt F x} ≤ ((d - 2 : ℕ) : ℝ≥0∞) := by
  sorry

end OMA.S_mo_468469
