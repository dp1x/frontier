import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.QuadraticDiscriminant

/-!
Source: https://mathoverflow.net/questions/331545

The centered three-point scheme for the wind equation admits an explicit
step in the centered slope. Coefficients are sampled at the current grid
point. This characterizes every discrete interior step, including negative
discriminants and vanishing quadratic or linear coefficients. A candidate
profile still has to meet the specified boundary data.
-/
namespace OMA.S_mo_331545

noncomputable def slopes (A B C : ℝ) : Set ℝ :=
  if A = 0 then
    if B = 0 then (if C = 0 then Set.univ else ∅) else {-C / B}
  else if 0 ≤ discrim A B C then
    {(-B + Real.sqrt (discrim A B C)) / (2*A),
     (-B - Real.sqrt (discrim A B C)) / (2*A)}
  else ∅

theorem main : ∀ (a b c d e f h prev u next : ℝ), 0 < h →
    let v := (next-prev)/(2*h)
    let w := (next-2*u+prev)/h^2
    a*v^2 + b*v*w + c*u + d*v + e*u^2 + f = 0 ↔
    ∃ s ∈ slopes (a+2*b/h) (d+2*b*(prev-u)/h^2) (c*u+e*u^2+f),
      next = prev+2*h*s := by
  sorry

end OMA.S_mo_331545
