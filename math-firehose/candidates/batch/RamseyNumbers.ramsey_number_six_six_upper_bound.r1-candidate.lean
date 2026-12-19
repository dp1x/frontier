import FormalConjectures.Wikipedia.RamseyNumbers

-- Problem: Ramsey numbers — ramsey number six six upper bound
-- Upstream: FormalConjectures/Wikipedia/RamseyNumbers.lean (declaration RamseyNumbers.ramsey_number_six_six_upper_bound)
-- Strategy:
--   1. Stage 1 deterministic sweep, in order: grind, aesop, omega, simp,
--      norm_num, simp_all, linarith, nlinarith, ring, positivity, tauto,
--      field_simp, grobner, linear_combination. None can close the goal: it is
--      a statement quantifying over all graphs on Fin 165, not an arithmetic,
--      ring, or propositional goal, and no tactic performs the required
--      finite-graph search.
--   2. Stage 2 manual: unfold IsGraphRamsey. The pinned API offers only
--      IsGraphRamsey.succ (monotone in the vertex count, wrong direction for
--      an upper bound) and IsGraphRamsey.symm; neither lowers the vertex bound.
--   3. Premise search (loogle, 2 queries, both cached on R:): the index has no
--      declaration for classicalRamsey / graphRamsey. Reading the pinned
--      FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal shows only
--      Combinatorics.hypergraphRamsey_two_le_four_pow : R_2(k) ≤ 4 ^ k
--      (4096 at k = 6) and the binomial Erdős–Szekeres bound (252 at 6, 6).
--      The elementary recurrence R(k,l) ≤ R(k-1,l) + R(k,l-1) gives 178 using
--      the literature value R(5,5) ≤ 46. The bound R(6,6) ≤ 165 is a
--      computer-assisted result recorded in Radziszowski's survey DS1 and is
--      not formalized at the pin.
-- UNVERIFIED: no local Lean; the kernel check happens only in CI.

theorem OMA.solution : type_of% @RamseyNumbers.ramsey_number_six_six_upper_bound := by
  show RamseyNumbers.IsGraphRamsey 165 6 6
  unfold RamseyNumbers.IsGraphRamsey
  intro G hG
  -- GAP (not closed): for an arbitrary G : SimpleGraph (Fin 165) we must
  -- exhibit a 6-clique or a 6-element independent set. This is exactly
  -- R(6,6) ≤ 165, which no pinned library proves.
