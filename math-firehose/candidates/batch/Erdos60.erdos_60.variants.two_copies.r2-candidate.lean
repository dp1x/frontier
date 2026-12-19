import FormalConjectures.ErdosProblems.60

-- Problem: Erdős Problem 60 — two copies
-- Upstream: FormalConjectures/ErdosProblems/60.lean (declaration Erdos60.erdos_60.variants.two_copies)
-- Strategy: (UNVERIFIED: no local Lean on this host, nothing here was compiler-checked)
--   Stage 1, deterministic closers in the brief's order:
--     grind          - no combinatorics lemma relates extremalNumber to two C4 copies
--     aesop          - same; the target is a Filter.Eventually statement
--     omega          - no arithmetic content
--     simp           - no simp lemma reduces extremalNumber n (cycleGraph 4) or the ncard
--     norm_num       - not a numeric goal
--     simp_all       - nothing in the hypotheses is a simp fact
--     linarith       - no linear arithmetic structure
--     nlinarith      - no polynomial arithmetic structure
--     ring           - no ring expression
--     positivity     - no order-of-operations goal
--     tauto          - not a propositional tautology
--     field_simp     - no division
--     grobner        - no polynomial ideal content
--     linear_combination - nothing to combine
--   Stage 2, manual reduction (the part carried out below):
--     a. IsContained.of_extremalNumber_lt_card_edgeFinset : the hypothesis gives a C4 copy;
--     b. copyCount_pos : hence 0 < G.copyCount (cycleGraph 4), and the set of subgraphs
--        isomorphic to C4 is nonempty (IsContained.exists_iso_subgraph);
--     c. le_card_edgeFinset_killCopies_add_copyCount :
--        edgeFinset.card - extremalNumber n (cycleGraph 4) ≤ copyCount (cycleGraph 4),
--        i.e. exactly one copy when the hypothesis is one edge above the extremal number.
--   Missing step: 2 ≤ { H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }.ncard,
--     equivalently 2 ≤ G.copyCount (cycleGraph 4). This is the Erdős–Simonovits
--     two-copies conjecture. I could not prove it. Whether it is open or has a known
--     proof is unclear: formal-conjectures tags the declaration `research solved`, but
--     the OMA registry lists the problem as `solved: false`, and the pinned source is
--     itself a `sorry`.
-- UNVERIFIED: no local Lean; the kernel check happens only in CI.

open SimpleGraph Filter

theorem OMA.solution : type_of% @Erdos60.erdos_60.variants.two_copies := by
  classical
  rw [Filter.eventually_atTop]
  refine ⟨5, ?_⟩
  intro n hn G hdec hG
  -- Stage 2a: more than ex(n, C4) edges force a copy of C4.
  have hC4 : (cycleGraph 4).IsContained G :=
    IsContained.of_extremalNumber_lt_card_edgeFinset (by simpa using hG)
  -- Stage 2b: at least one copy, and the corresponding subgraph set is nonempty.
  have h1 : 0 < G.copyCount (cycleGraph 4) := copyCount_pos.mpr hC4
  have hne : { H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }.Nonempty := by
    obtain ⟨H', ⟨e⟩⟩ := hC4.exists_iso_subgraph
    exact ⟨H', ⟨e.symm⟩⟩
  have hpos : 0 < { H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }.ncard :=
    Set.ncard_pos.mpr hne
  -- Stage 2c/d: the target asks for `2 ≤ ...`; neither `h1` nor `hpos` gives a second
  -- copy, and no argument in the pinned API does. Deliberately left open.
  skip
