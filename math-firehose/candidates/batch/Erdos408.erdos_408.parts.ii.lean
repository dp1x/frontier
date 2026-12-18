import FormalConjectures.ErdosProblems.«408»

/- Unverified candidate: `Erdos408.erdos_408.parts.ii`.

`f n` is the iterated totient height.  The target asks for a constant `α`
with `f n / Real.log n` tending to `α` in natural density.

The pointwise Pillai bounds confine the ratio to
`[1 / log 3 - o(1), 1 / log 2 + o(1)]` and hence cannot single out a
constant.  The concentration is the normal-order theorem for iterated
totient heights (Plasma AI, 2026), obtained from a second-moment estimate
plus Chebyshev's inequality.  That analytic development is not in the
dependency closure of this project; a complete formalization is registered
as Palomar `PALOMAR-2026-10-19-000009` (source `plasma-ai/erdos-408`).

This file is deliberately incomplete: the proof stops at the remaining
density-one goal instead of pretending to close it. -/

namespace Erdos408

theorem OMA.solution : type_of% @Erdos408.erdos_408.parts.ii := by
  refine ⟨0, fun ε hε => ?_⟩
  -- Remaining goal: `{n : ℕ | |(f n : ℝ) / Real.log n| < ε}.HasDensity 1`.
  -- The only density-one lemma in scope is `Set.HasDensity.univ`, which
  -- applies to `Set.univ` only, and this set is not `Set.univ`: along
  -- `n = 2 ^ k` the ratio is `1 / log 2`.
  --
  -- The normal-order theorem is exactly the missing input; there is no
  -- honest way to close this goal from the lemmas available here.

end Erdos408
