import Mathlib

/-!
# Polyakov's complex integral and the proposed mean substitution

Source: https://mathoverflow.net/questions/203935
Credit: @seionwon

Write N = T/ε and let N tend to infinity through the positive integers. The
source asks an open-ended question about evaluating its particular test
function at the mean. The statements below make the comparison precise,
both at each fixed real R in the question and on the scale of the peak.
The mean is defined by integration against the actual complex weight.
The quotient uses the exact normalized integral in its numerator.
-/

namespace OMA.S_mo_203935

open MeasureTheory Filter
open scoped BigOperators Topology

noncomputable def point (c x : ℝ) : ℂ :=
  (x : ℂ) - Complex.I * (c : ℂ)

noncomputable def weight (ε c x : ℝ) : ℂ :=
  (point c x)⁻¹ ^ 2 * Complex.exp (Complex.I * (ε : ℂ) * point c x)

noncomputable def timeSum {N : ℕ} (ε c : ℝ) (x : Fin N → ℝ) : ℂ :=
  -Complex.I * (ε : ℂ) * ∑ j, (point c (x j))⁻¹

noncomputable def phi (R : ℝ) (s : ℂ) : ℂ :=
  s⁻¹ ^ 2 * Complex.exp (-((R : ℂ) ^ 2) / s)

noncomputable def mass (ε c : ℝ) : ℂ :=
  ∫ x : ℝ, weight ε c x

/-- Independence makes this the mean of the sum under the normalized product. -/
noncomputable def meanTime (N : ℕ) (T c : ℝ) : ℂ :=
  let ε := T / (N : ℝ)
  (-Complex.I) * (ε : ℂ) * (N : ℂ) *
    ((∫ x : ℝ, weight ε c x * (point c x)⁻¹) / mass ε c)

noncomputable def integrand (N : ℕ) (T c R : ℝ) (x : Fin N → ℝ) : ℂ :=
  let ε := T / (N : ℝ)
  (∏ j, weight ε c (x j)) * phi R (timeSum ε c x)

noncomputable def normalized (N : ℕ) (T c R : ℝ) : ℂ :=
  (∫ x : Fin N → ℝ, integrand N T c R x) / mass (T / (N : ℝ)) c ^ N

noncomputable def ratio (N : ℕ) (T c R : ℝ) : ℂ :=
  normalized N T c R / phi R (meanTime N T c)

/-- For a fixed nonzero displacement the proposed substitution is not a relative
asymptotic. At the diffusive scale it is a relative asymptotic. At the origin
the first additive error has order N. All normalizations refer to the
Lebesgue integrals in the question. -/
theorem main : ∀ T c : ℝ, 0 < T → 0 < c →
    (∀ N : ℕ, 0 < N →
      mass (T / (N : ℝ)) c = -2 * (Real.pi : ℂ) * ((T / (N : ℝ) : ℝ) : ℂ) ∧
      meanTime N T c = (T : ℂ) ^ 2 / (2 * (N : ℂ))) ∧
    (∀ (N : ℕ), 5 ≤ N → ∀ R : ℝ, Integrable (integrand N T c R)) ∧
    (∀ R : ℝ, R ≠ 0 →
      Tendsto (fun N : ℕ => ratio N T c R) atTop (𝓝 0)) ∧
    (∀ r : ℝ, Tendsto (fun N : ℕ => ratio N T c (T * r / Real.sqrt N))
      atTop (𝓝 1)) ∧
    Tendsto (fun N : ℕ => (normalized N T c 0 - phi 0 (meanTime N T c)) / (N : ℂ))
      atTop (𝓝 (-4 / (T : ℂ) ^ 4)) := by
  sorry

end OMA.S_mo_203935
