import FormalConjectures.Wikipedia.CramerConjecture

-- Problem: Baker–Harman–Pintz Bound
-- Upstream: FormalConjectures/Wikipedia/CramerConjecture.lean (declaration CramerConjecture.cramer_conjecture.variants.baker_harman_pintz)
-- Strategy: no honest proof found: the target is the Baker–Harman–Pintz theorem (2001), a deep
--   sieve/analytic-number-theory result, and at the pin the upstream declaration is unproved.
-- Strategy: stage 1, in the brief's order, documented one per line and kept below under `try`
--   (so the file stays a single attempt if one unexpectedly closes the goal): grind, aesop, omega,
--   simp, norm_num, simp_all, linarith, nlinarith, ring, positivity, tauto, field_simp, grobner,
--   linear_combination. By inspection none can manufacture a short-interval prime-gap bound.
-- Strategy: stage 2 (Loogle, pin Mathlib): the n-th prime lemmas available are
--   Nat.add_two_le_nth_prime (n + 2 ≤ p_n) and Nat.isEquivalent_nth_prime_succ (WeakPNT,
--   p_{n+1} ~ p_n). Even the latter yields only primeGap = o(p_n), i.e. O(p_n), never O(p_n^0.525).
-- Strategy: stage 2 (upstream OMA reduction tree, not part of the formal-conjectures pin): the
--   merged reduction R1 reduces the target to H1 (a weighted second-difference lower bound for
--   the integrated Chebyshev sum) and H2 (negligibility of higher prime powers). Its H1 step is
--   itself reduced to a short-interval von Mangoldt lower bound
--   c * h ≤ ∑ k ∈ Ico (a+h-h/2) (a+h+h/2), Λ k, with h ≈ 2 * x^0.525, which is precisely the
--   BHP-strength analytic input. No premise at the pin proves that bound.
-- UNVERIFIED: no local Lean; the kernel check happens only in CI. This file is an honest partial
-- attempt and does not compile.

theorem OMA.solution : type_of% @CramerConjecture.cramer_conjecture.variants.baker_harman_pintz := by
  -- Stage 1: deterministic closers in the brief's order.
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

-- Stage 2 notes (verdict: no honest proof at this pin).
--
-- Goal after `type_of%`: (fun n => (primeGap n : ℝ)) =O[Filter.atTop]
--   (fun n => (Nat.nth Nat.Prime n : ℝ) ^ (0.525 : ℝ)).
-- `Asymptotics.IsBigO` is an eventual norm bound, so this needs an eventual upper bound
-- primeGap n ≤ C * (p_n)^0.525. What the pin provides:
-- * `Nat.add_two_le_nth_prime` only lower-bounds p_n.
-- * `Nat.isEquivalent_nth_prime_succ` (Mathlib.NumberTheory.LSeries.WeakPNT) gives p_{n+1} ~ p_n,
--   hence primeGap = o(p_n); an eventual bound by any power p_n^θ with θ < 1 does not follow.
-- * Bertrand (primes between m and 2m) gives primeGap n < p_n, i.e. only O(p_n).
-- * The upstream declaration of the target is unproved at the pin, so citing it would be circular.
-- The remaining mathematical content is the Baker–Harman–Pintz theorem itself, so the final tactic
-- attempt above is the full stage-1 chain and the goal is expected to remain open.
