import OMAReductions.R_opg_d_urers_conjecture_R1_H2_R1

/-!
# Attempt: `opg-d-urers-conjecture.R1.H2.R1.H2`

Target: `OMA.R_opg_d_urers_conjecture_R1_H2_R1.H2`, the `8 ≤ S.card` case of
the Dürer-Shephard edge-unfolding problem.

The target is the open core of Dürer's conjecture: no non-overlapping edge
unfolding construction is known for general convex 3-polytopes, and Mathlib has
no theory of polyhedral unfoldings. No proof of `H2` is produced here (an
unproved placeholder would fail the kernel check); see `notes.md`.

What is proved below is the exact position of `H2` in the reduction tree:
`H2` is a sub-case of the parent `6 ≤ S.card` core, and conversely, given the
`6-7` vertex case `H1`, the parent core reduces back to `H2` through `main`.
-/

namespace OMA.R_opg_d_urers_conjecture_R1_H2_R1

open OMA.S_opg_d_urers_conjecture Set

/-- The `8 ≤ S.card` case is a sub-case of the parent `6 ≤ S.card` core. -/
theorem H2_of_parent (h : OMA.R_opg_d_urers_conjecture_R1.H2) : H2 :=
  fun S hS h0 hirr => h S (by omega) ⟨0, h0⟩ hirr

/-- Given the `6-7` vertex case `H1`, the target `H2` is equivalent to the
parent `6 ≤ S.card` core (the forward direction is `main`). -/
theorem H2_iff_parent (h1 : H1) : H2 ↔ OMA.R_opg_d_urers_conjecture_R1.H2 :=
  ⟨fun h2 => OMA.R_opg_d_urers_conjecture_R1_H2_R1.main h1 h2, H2_of_parent⟩

end OMA.R_opg_d_urers_conjecture_R1_H2_R1
