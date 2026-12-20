import OMAStatements.S_oeis_a389614

/-!
Candidate proof for `OMA.S_oeis_a389614.main` (OEIS A389614).

`a` is *defined* as the OEIS closed form, so the conjecture is definitional:
`a n` and the right-hand side are the same term.

UNVERIFIED locally (local Lean is disabled on this host); kernel check in CI.
-/

open OMA.S_oeis_a389614

theorem OMA.solution : type_of% @OMA.S_oeis_a389614.main := by
  intro n
  rfl
