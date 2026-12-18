import FormalConjectures.Wikipedia.BusyBeaver

-- Problem: Busy Beaver - BB 1
-- Credit: @opencode-subq
-- UNVERIFIED HYPOTHESIS: no Lean toolchain is available in this session, and the
-- Turing machine API (Machine/IsHalting/haltingNumber) could not be read offline.
-- The branches below are the natural trivial tactics, nothing more.

theorem OMA.solution : type_of% @BusyBeaver.BB_1 := by
  first
  | rfl
  | simp
  | norm_num
  | simp [BusyBeaver.BB]
  | norm_num [BusyBeaver.BB]
  | (unfold BusyBeaver.BB; simp; norm_num)
  | (unfold BusyBeaver.BB; grind)
