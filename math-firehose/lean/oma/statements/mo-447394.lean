import Mathlib

/-!
# Identifying Gerald Edgar's Apery limit

Question: Gerald Edgar, https://mathoverflow.net/questions/447394
Identification: pisco, https://mathoverflow.net/a/516101
Reference: Kam Cheong Au, Holonomic sequences arising from meromorphic modular
forms, Example 8.6, https://arxiv.org/html/2610.17240v1#S8.SS2
Formalization: @momiji555, assisted by codex (gpt-6.1-sol).

This records an already known identification, not a new irrationality result.
The recurrence below is the question's recurrence shifted by one and multiplied
by four. A has initial values (1, 5/2), and B has initial values (0, 1).
The number requested is lim A_n/B_n, approximately 2.49532253713460865878.
The period in Example 8.6 is its RECIPROCAL, approximately 0.40074979691735762467.
On the positive imaginary axis eta is positive real. Thus the positive real
square root fixes the branch of the eta quotient. Substituting tau = i*t in
(2*pi*i)^2 integral_0^(i*infinity) tau*F(tau) d tau gives the real integral
4*pi^2 integral_0^infinity t*F(i*t) dt used here. Integrability is explicit.
-/

namespace OMA.S_mo_447394

open Filter MeasureTheory Set

def recurrence (a₀ a₁ : ℚ) : ℕ → ℚ
  | 0 => a₀
  | 1 => a₁
  | n + 2 =>
      (2 * (68 * (n : ℚ) ^ 2 + 170 * n + 107) * recurrence a₀ a₁ (n + 1) -
        (2 * (n : ℚ) + 1) ^ 2 * recurrence a₀ a₁ n) /
        (4 * ((n : ℚ) + 2) ^ 2)

abbrev A := recurrence 1 (5 / 2)
abbrev B := recurrence 0 1

noncomputable def etaImag (t : ℝ) : ℝ :=
  (ModularForm.eta ((t : ℂ) * Complex.I)).re

noncomputable def periodKernel (t : ℝ) : ℝ :=
  4 * Real.pi ^ 2 * t *
    Real.sqrt (etaImag t ^ 9 * etaImag (6 * t) ^ 9 /
      (etaImag (2 * t) ^ 3 * etaImag (3 * t) ^ 3))

noncomputable def period : ℝ := ∫ t in Ioi (0 : ℝ), periodKernel t

theorem main :
    IntegrableOn periodKernel (Ioi (0 : ℝ)) ∧ 0 < period ∧
    Irrational period ∧
    Tendsto (fun n : ℕ => (A (n + 1) : ℝ) / (B (n + 1) : ℝ))
      atTop (nhds period⁻¹) := by
  sorry

end OMA.S_mo_447394

