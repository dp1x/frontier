import Mathlib

/-!
# Throwing darts at a barn and putting a bullseye around them

Source: https://mathoverflow.net/questions/235288
Credit: @koganei

Use the large Euclidean ball of radius r suggested in the question. The darts
form an ordered n-tuple with product Lebesgue measure. A single freely chosen
unit ball must contain all the darts. Both n and the barn radius tend to infinity.
The last limit states the shrinking alternative in the question about dimension.
-/

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_235288

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def configurations (d n : ℕ) (r : ℝ) : Set (Fin n → Space d) :=
  {x | (∀ i, ‖x i‖ ≤ r) ∧ ∃ center : Space d, ∀ i, ‖x i - center‖ ≤ 1}

noncomputable def ratio (d n : ℕ) (r : ℝ) : ℝ :=
  ((Measure.pi (fun _ : Fin n => (volume : Measure (Space d)))) (configurations d n r)).toReal /
    ((volume (Metric.closedBall (0 : Space d) r)).toReal *
      (volume (Metric.closedBall (0 : Space d) 1)).toReal ^ (n - 1) * (n : ℝ) ^ d)

theorem main :
    ∃ C : ℕ → ℝ, (∀ d, 0 < d → 0 < C d ∧
      ∀ r : ℕ → ℝ, Tendsto r atTop atTop →
        Tendsto (fun n => ratio d n (r n)) atTop (𝓝 (C d))) ∧
      Tendsto C atTop (𝓝 0) := by
  sorry

end OMA.S_mo_235288
