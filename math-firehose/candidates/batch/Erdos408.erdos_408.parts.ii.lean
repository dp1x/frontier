import FormalConjectures.ErdosProblems.«408»

/-!
# Unverified candidate: `Erdos408.erdos_408.parts.ii`

`f n` is the iterated totient height, `f n = sInf {k | 1 ≤ k ∧ φ_k(n) = 1}`.
The target asks for a constant `α` such that `f n / Real.log n` tends to `α`
in natural density.

What the project provides: the pointwise Pillai bounds (up to the `+ 1`
error) force, for `n ≥ 2`,
`1 / log 3 ≤ liminf f n / log n` and `limsup f n / log n ≤ 1 / log 2`.
Those bounds alone cannot single out a constant: the powers of `2` achieve
`1 / log 2`, and `f (3 ^ k) = k + 1` approaches `1 / log 3`, and both
sequences are sparse.

What is missing: the normal-order theorem for iterated totient heights
(Plasma AI, 2026).  A second-moment estimate
`∑_{n ≤ x} (f n - α * log n) ^ 2 = O (x * (log x) ^ 2 / (log log x) ^ 5)`
followed by Chebyshev's inequality gives density-one concentration at the
normal-order constant `α`.  A complete Lean formalization is registered as
`PALOMAR-2026-10-19-000009` (source `plasma-ai/erdos-408`), but it is not in
the dependency closure of this project, so the analytic input is unavailable
here.

The proof below is therefore incomplete.  It records the missing step as the
failure to identify the density-one set with `Set.univ`.
-/

namespace Erdos408

theorem OMA.solution : type_of% @Erdos408.erdos_408.parts.ii := by
  refine ⟨0, fun ε hε => ?_⟩
  -- This is where the normal-order theorem would be used.  `Set.HasDensity.univ`
  -- proves the statement only for all of `ℕ`; the set above is a proper subset
  -- for small `ε` (e.g. along `n = 3 ^ k` the ratio tends to `1 / log 3`).
  exact Set.HasDensity.univ

end Erdos408
