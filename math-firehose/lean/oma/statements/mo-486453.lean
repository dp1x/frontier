import Mathlib

/-!
# Explicit Buchstab bounds in Maier's theorem

Source: https://mathoverflow.net/questions/486453

The question asks for bounds on the lower and upper limits of Maier's
prime-counting ratio. These are the bounds in Theorem 28.20 of Vaughan's number theory notes.
The continuous Buchstab function is specified by its initial values and
integral recurrence.

Reference: https://personal.science.psu.edu/rcv4/Vol3/Vol3.pdf#page=255.
-/

namespace OMA.S_mo_486453

open Filter
open scoped Interval

def IsBuchstab (w : ℝ → ℝ) : Prop :=
  ContinuousOn w (Set.Ici 1) ∧
    (∀ t : ℝ, 1 ≤ t → t ≤ 2 → w t = t⁻¹) ∧
    ∀ t : ℝ, 2 < t → t * w t = 1 + ∫ u in (1 : ℝ)..(t - 1), w u

noncomputable def primeCount (x : ℝ) : ℝ :=
  Nat.primeCounting ⌊x⌋₊

noncomputable def shortIntervalRatio (a x : ℝ) : EReal :=
  (((primeCount (x + Real.rpow (Real.log x) a) - primeCount x) /
    Real.rpow (Real.log x) (a - 1)) : ℝ)

theorem main :
    ∃ w : ℝ → ℝ, IsBuchstab w ∧
      ∀ a t : ℝ, 1 < a → a < t →
        let bound : EReal := (Real.exp Real.eulerMascheroniConstant * w t : ℝ)
        liminf (shortIntervalRatio a) atTop ≤ bound ∧
          bound ≤ limsup (shortIntervalRatio a) atTop := by
  sorry

end OMA.S_mo_486453
