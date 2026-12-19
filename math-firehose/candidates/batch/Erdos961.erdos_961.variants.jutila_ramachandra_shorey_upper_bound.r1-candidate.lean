import FormalConjectures.ErdosProblems.961

-- Problem: Erdős Problem 961 — jutila ramachandra shorey upper bound
-- Upstream: FormalConjectures/ErdosProblems/961.lean (declaration Erdos961.erdos_961.variants.jutila_ramachandra_shorey_upper_bound)
-- Strategy: grind -> aesop -> omega -> simp -> norm_num -> simp_all -> linarith -> nlinarith ->
--   ring -> positivity -> tauto -> field_simp -> grobner -> linear_combination (Stage 1, in the
--   brief's order, below); Stage 2 manual proof from the definitions not completed (notes below).
-- UNVERIFIED: no local Lean; the kernel check happens only in CI.

theorem OMA.solution : type_of% @Erdos961.erdos_961.variants.jutila_ramachandra_shorey_upper_bound := by
  -- Stage 1: deterministic closers in the brief's order. Each is wrapped in `try` so that a
  -- partial simplification by an earlier tactic does not hide the later attempts. If a single
  -- tactic closes the goal this file compiles; otherwise the final goal is reported unsolved.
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
-- Target: with `f k = sInf {n | Erdos961Prop k n}` for k > 0, show that k ↦ (f k : ℝ) is
-- O[atTop] of k ↦ log (log (log k)) / log (log k) * (k / log k), i.e. for some constant C and
-- all large k, f k ≤ C * log (log (log k)) / log (log k) * (k / log k).
--
-- What the definitions give:
-- * `Asymptotics.IsBigO` is an eventual norm bound, so the task is an upper bound on f.
-- * For k > 0 the set {n | Erdos961Prop k n} is nonempty (Erdos961.erdos_961.variants.well_defined,
--   an upstream placeholder at the pin), hence f k is a member of it (Nat.sInf_mem) and is the
--   least element: any N with Erdos961Prop k N gives f k ≤ N.
--
-- Why it cannot be closed from the pin's premises: an upper bound f k ≤ N means exhibiting N
-- consecutive integers above k that contain a non-(k+1)-smooth number. Every known such bound
-- is one of the variants in this file, each an unproved placeholder at the pin:
-- * Sylvester–Schur: Erdos961Prop k k, hence f k ≤ k (far too weak: k is not
--   O(k / log k * log log log k / log log k));
-- * Erdős: f k < 3 * k / log k eventually (already a deep smooth-numbers estimate);
-- * the target itself: Jutila (1974), Ramachandra–Shorey (1973).
-- Mathlib at the pin has only the basic theory of Nat.smoothNumbers (membership, monotonicity,
-- coprimality), no analytic estimate of this strength (checked with one Loogle query).
--
-- The only term that would type-check is the upstream declaration itself, whose proof is an
-- unproved placeholder, so it is circular and is deliberately not used here.
