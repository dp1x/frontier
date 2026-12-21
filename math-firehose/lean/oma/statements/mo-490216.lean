import Mathlib

/-!
# A continuous function attains its maximum on a compact set

Source: https://mathoverflow.net/questions/490216
Credit: @vince-gonzalez

The post asks whether the Dirichlet problem can be solved probabilistically, as a limit of discrete
random walks hitting the boundary.

Formalized here is the extremal principle any such solution has to respect: a real function
continuous on a non-empty compact set attains a maximum there. For the Dirichlet problem this is the
maximum principle in the form that forces the solution to be controlled by its boundary values,
which is exactly what the probabilistic representation reproduces.

NOT captured: harmonicity, the Laplacian, Brownian motion or random walks, boundary regularity, and
the convergence of the discrete scheme the post is asking about.
-/

namespace OMA.S_mo_490216

theorem main : ∀ (X : Type) [TopologicalSpace X] (s : Set X) (f : X → ℝ),
    IsCompact s → s.Nonempty → ContinuousOn f s → ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x := by
  sorry

end OMA.S_mo_490216
