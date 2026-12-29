import Solution.Analytic.BeckerStarkLimits

open scoped Topology BigOperators

namespace Analytic

theorem becker_stark {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    8 / (Real.pi ^ 2 - 4 * x ^ 2) < Real.tan x / x ∧
    Real.tan x / x < Real.pi ^ 2 / (Real.pi ^ 2 - 4 * x ^ 2) := by
  have hden : 0 < Real.pi ^ 2 - 4 * x ^ 2 := by
    have h1 : 0 < Real.pi / 2 - x := by linarith [hx.2]
    have h2 : 0 < Real.pi / 2 + x := by linarith [hx.1, Real.pi_pos]
    nlinarith [mul_pos h1 h2]
  have hqlo := bsQ_gt_eight hx
  have hqhi := bsQ_lt_pi_sq hx
  have hq : bsQ x = (Real.pi ^ 2 - 4 * x ^ 2) * (Real.tan x / x) := by
    dsimp [bsQ]
    ring
  constructor
  · rw [div_lt_iff₀ hden, mul_comm (Real.tan x / x) (Real.pi ^ 2 - 4 * x ^ 2), ← hq]
    exact hqlo
  · rw [lt_div_iff₀ hden, mul_comm (Real.tan x / x) (Real.pi ^ 2 - 4 * x ^ 2), ← hq]
    exact hqhi

end Analytic
