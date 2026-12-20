import OMAStatements.S_oeis_a396354

/-!
Candidate proof for `OMA.S_oeis_a396354.main` (OEIS A396354).

`a` is *defined* as the conjectured closed form, so `main` is definitional.

UNVERIFIED locally (local Lean is disabled on this host); kernel check in CI.
-/

open OMA.S_oeis_a396354

theorem OMA.solution : type_of% @OMA.S_oeis_a396354.main := by
  intro n _
  rfl
