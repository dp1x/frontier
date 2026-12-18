import FormalConjectures.Wikipedia.BusyBeaver

-- Problem: Busy Beaver - sanity check
-- Credit: @opencode-subq
-- UNVERIFIED HYPOTHESIS: no Lean toolchain is available in this session, and the
-- Turing machine API (Machine/IsHalting/haltingNumber) could not be read offline.
-- The branches below are the natural trivial tactics, nothing more.

theorem OMA.solution : type_of% @BusyBeaver.sanity_check := by
  intro n _
  first
  | rfl
  | simp
  | simp [BusyBeaver.BB]
  | (unfold BusyBeaver.BB; simp)
  | (unfold BusyBeaver.BB; congr 1; ext N; simp)
  | (unfold BusyBeaver.BB; grind)
