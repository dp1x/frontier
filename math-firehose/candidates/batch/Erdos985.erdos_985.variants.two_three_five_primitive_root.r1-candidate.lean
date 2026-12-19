import FormalConjectures.ErdosProblems.985

-- Problem: Erdős Problem 985 — two three five primitive root
-- Upstream: FormalConjectures/ErdosProblems/985.lean (declaration Erdos985.erdos_985.variants.two_three_five_primitive_root)
-- Strategy:
--   1. grind              : no
--   2. aesop              : no
--   3. omega              : no
--   4. simp               : no
--   5. norm_num           : no
--   6. simp_all           : no
--   7. linarith           : no
--   8. nlinarith          : no
--   9. ring               : no
--  10. positivity         : no
--  11. tauto              : no
--  12. field_simp         : no
--  13. grobner            : no
--  14. linear_combination : no
--  15. manual             : the target is Heath-Brown's theorem (at least one of 2, 3, 5 is a
--                           primitive root for infinitely many primes). The pinned libraries
--                           contain no such theorem; the only primitive-root material is
--                           Artin's conjecture, which is open. The reduction below lands
--                           exactly on Artin's conjecture for the base 2.
-- UNVERIFIED: no local Lean; the kernel check happens only in CI.
-- No honest proof was found: the final subgoal is not provable from the pinned libraries.

theorem OMA.solution : type_of% @Erdos985.erdos_985.variants.two_three_five_primitive_root := by
  -- The union is infinite as soon as one of its three members is, and each member is an
  -- Artin-type primitive-root set. This reduces the target to the base-2 case:
  refine Set.Infinite.mono (s := {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = p - 1}) ?_ ?_
  · rintro p ⟨hp, h⟩
    exact ⟨hp, Or.inl h⟩
  · -- Remaining goal: `{p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = p - 1}.Infinite`,
    -- which is Artin's conjecture for a = 2 (still open, and not in the pinned libraries).
    grind
