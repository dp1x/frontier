import Solution.TrigClassic.Case1
import Solution.TrigClassic.Case2

open scoped BigOperators

namespace TrigClassic

theorem redheffer {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    (Real.pi ^ 2 - x ^ 2) / (Real.pi ^ 2 + x ^ 2) ≤ Real.sin x / x := by
  by_cases h : x ≤ Real.pi / 2
  · exact redheffer_left_half hx h
  · exact redheffer_right_half hx (lt_of_not_ge h)

end TrigClassic
