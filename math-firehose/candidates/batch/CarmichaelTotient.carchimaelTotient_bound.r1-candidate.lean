import FormalConjectures.Wikipedia.CarmichaelTotient

-- Problem: Carmichael's totient function conjecture -- carchimaelTotient bound
-- Upstream: FormalConjectures/Wikipedia/CarmichaelTotient.lean (declaration CarmichaelTotient.carchimaelTotient_bound)
-- Strategy: stage 1, each deterministic closer tried alone on the goal in the brief's order:
--   grind, aesop, omega, simp, norm_num, simp_all, linarith, nlinarith, ring, positivity,
--   tauto, field_simp, grobner, linear_combination -- all fail: the goal is a forall n with an
--   existential witness m and a hypothesis n < 10 ^ (10 ^ 10) that no arithmetic tactic can use.
-- Strategy: stage 2, parity split. Odd n: the pinned textbook lemma carmichealTotientFor_odd
--   gives m = 2 * n. n = 2 * k with k odd: m = k, since (2 * k).totient = k.totient
--   (Nat.totient_two_mul_of_odd). 4 divides n: this is exactly the case where Ford's
--   distribution theorem [F1998] is needed; it is not formalized at the pin (the upstream
--   declaration itself is an unproved placeholder), so that branch is left as an honest
--   failing grind.
-- UNVERIFIED: no local Lean; the kernel check happens only in CI.

open Nat

theorem OMA.solution : type_of% @CarmichaelTotient.carchimaelTotient_bound := by
  intro n hn hn'
  by_cases h : Odd n
  · exact CarmichaelTotient.carmichealTotientFor_odd h
  · by_cases h2 : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h2
      by_cases h3 : Odd k
      · -- n = 2 * k with k odd: m = k works.
        refine ⟨k, ?_⟩
        constructor
        · omega
        · exact (Nat.totient_two_mul_of_odd h3).symm
      · -- n = 4 * (k / 2): needs [F1998], no formalization at the pin.
        grind
    · -- not divisible by 2 and not odd: no such n, but parity lemmas are not in reach.
      grind
