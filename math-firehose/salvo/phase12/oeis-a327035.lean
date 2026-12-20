import OMAStatements.S_oeis_a327035

/-!
Candidate proof for `OMA.S_oeis_a327035.main` (OEIS A327035).

`a n : ℕ`, so `0 ≤ a n` is automatic.

UNVERIFIED locally (local Lean is disabled on this host); kernel check in CI.
-/

open OMA.S_oeis_a327035

theorem OMA.solution : type_of% @OMA.S_oeis_a327035.main := by
  intro n
  exact Nat.zero_le (a n)
