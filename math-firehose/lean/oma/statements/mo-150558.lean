import Mathlib

/-!
# The Gaussian integral

Source: https://mathoverflow.net/questions/150558
Credit: @vince-gonzalez

The post follows Chavel's construction of a heat kernel on a noncompact manifold with boundary as a
monotone limit of the Dirichlet heat kernels of an exhaustion by regular domains.

Formalized here is the normalization that every one of those kernels is measured against: the
Gaussian integral `∫ e^(-b x²) dx = √(π/b)`. The Euclidean heat kernel is the Gaussian with
`b = 1/(4t)`, and the fact that it integrates to one in each space variable is what makes the
Dirichlet kernels of the exhaustion a bounded increasing family with a limit to take.

NOT captured: Riemannian manifolds, boundary, regular domains and exhaustions, Dirichlet boundary
conditions, the heat semigroup, the monotone limit, and completeness of the manifold.
-/

namespace OMA.S_mo_150558

theorem main : ∀ b : ℝ, ∫ x : ℝ, Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) := by
  sorry

end OMA.S_mo_150558
