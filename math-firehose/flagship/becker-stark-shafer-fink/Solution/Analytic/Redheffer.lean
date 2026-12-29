import Solution.Analytic.RedhefferLeft
import Solution.Analytic.RedhefferRight

open scoped BigOperators

namespace Analytic

theorem redheffer_lt {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    (Real.pi ^ 2 - x ^ 2) / (Real.pi ^ 2 + x ^ 2) < Real.sin x / x := by
  by_cases h : x ≤ Real.pi / 2
  · exact redheffer_left_half hx h
  · exact redheffer_right_half hx (lt_of_not_ge h)

end Analytic
