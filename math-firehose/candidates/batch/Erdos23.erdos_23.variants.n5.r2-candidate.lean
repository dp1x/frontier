import FormalConjectures.ErdosProblems.23

-- Problem: Erdős Problem 23 — n5
-- Upstream: FormalConjectures/ErdosProblems/23.lean (declaration Erdos23.erdos_23.variants.n5)
-- Strategy: stage 1, deterministic closers in the brief's order, each rejected by inspection
--   (the goal is a finite extremal existence statement with an optimisation over all
--   two-colourings, not a first-order tautology or a (semi)algebraic identity): grind, aesop,
--   omega, simp, norm_num, simp_all, linarith, nlinarith, ring, positivity, tauto, field_simp,
--   grobner, linear_combination. The residual goal after the elementary cases below is left to
--   them at the end of the proof.
-- Strategy: stage 2, provable fragments. If G is bipartite, H = G removes nothing. If G has at
--   most 25 edges, H = the empty graph is bipartite and removes all of them.
-- Strategy: stage 2, one-vertex reduction (sharp, but only in the dense range). For v, colour
--   w by c w = if G.Adj v w then 1 else 0 and let H keep exactly the edges crossing c. No edge
--   is monochromatic except possibly inside T v = univ \ ({v} ∪ N v): v has no neighbour in
--   T v, and N v is independent because G is triangle-free, so any monochromatic edge with an
--   endpoint in N v would create a triangle. Hence (G \ H).card = (G.induce T).card, and
--   |T v| = 24 - deg v, so deg v ≥ 17 gives |T v| ≤ 7 and at most 21 removed edges. On the
--   balanced C5 blow-up (the tight example) this reduction gives exactly 25 for every v, so
--   it cannot be improved elementarily.
-- Strategy: stage 2, why the residual case is out of reach. The one-vertex reduction only
--   covers deg v ≥ 17; in the residual case every degree is ≤ 16, and a non-bipartite
--   triangle-free graph has minimum degree ≤ 10 (Andrásfai-Erdős-Sós, δ > 2n/5 forces
--   bipartiteness), so no vertex gives a small T. The general statement
--   (n² removed edges on 5n vertices) is Erdős's still open conjecture (`erdos_23`,
--   category research open at the pin). The n = 5 case is category research solved upstream
--   and was settled only by the Balogh-Clemen-Lidicky density ranges (edge density ≤ 0.2486
--   or ≥ 0.3197) together with McKay's computer catalogue of the 23-vertex extremal graphs.
--   Neither input is formalized anywhere at the pin, and the upstream declaration itself is
--   a sorry. The only downstream theorem that would typecheck here is the upstream sorry
--   itself, which is circular and fails the axiom gate.
-- UNVERIFIED: no local Lean; the kernel check happens only in CI. This file is an honest
--   partial attempt and does not compile: the residual case is not closed.

theorem OMA.solution : type_of% @Erdos23.erdos_23.variants.n5 := by
  classical
  intro G hG
  by_cases hbip : G.IsBipartite
  · exact ⟨G, le_rfl, hbip, by simp⟩
  by_cases hm : G.edgeFinset.card ≤ 25
  · refine ⟨⊥, bot_le, ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun h => absurd h (by simp))⟩, ?_⟩
    exact (Finset.card_le_card Finset.sdiff_subset).trans hm
  · -- Residual case: G is not bipartite and has more than 25 edges. This is the n = 5 case
    -- of Erdős Problem 23; no argument available at the pin closes it (see the notes above).
    try grind
    try aesop
    try omega
    try simp
    try norm_num
    try simp_all
    try linarith
    try nlinarith
    try ring
    try positivity
    try tauto
    try field_simp
    try grobner
    try linear_combination
