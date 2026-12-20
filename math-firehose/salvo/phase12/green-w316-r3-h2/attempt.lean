import OMAReductions.R_Green14_W_3_16_R3

/-!
# Attempt at `OMA.R_Green14_W_3_16_R3.H2`

Status: **partial**.  `H2` is the aperiodic half of the period split for the
two-colour van der Waerden number `W(3,16) = 238`.  Modulo the already proved
`periodic_case : H1` in the imported file, `H2` is equivalent to
`238 ∈ Green14.mixedMonoAPGuaranteeSet 3 16` (both directions are proved
below), that is, to the finite fact `W(3,16) = 238` attributed to
Ahmed-Kullmann-Snevily, whose upper bound is a computer verification.  No hand
proof is known, and the finite core is not proved here; see `notes.md`.

`H2` is a `def ... : Prop`, so the step target is the proposition itself:

  theorem OMA.solution : OMA.R_Green14_W_3_16_R3.H2 := by ...

Proved in this file:

* `green14_w316_blue_progression_of_no_red`: if no point is red, then
  `1, ..., 16` is a blue 16-term progression;
* `green14_w316_solution_of_guarantee`: membership of `238` in the guarantee
  set implies `H2`;
* `green14_w316_guarantee_of_solution`: `H2` together with `H1` gives
  membership of `238`.

The remaining goal of `solution` is the case in which a red point exists; it
is the finite core and is left open as a single placeholder.
-/

namespace OMA

open Set

/-- If no point of `Icc 1 238` is red, then `1, ..., 16` is a blue 16-term
progression. -/
theorem green14_w316_blue_progression_of_no_red (c : Icc (1 : ℕ) 238 → Fin 2)
    (hred : ∀ x : Icc (1 : ℕ) 238, c x ≠ 0) :
    ∃ s : Finset (Icc (1 : ℕ) 238),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 16 ∧ ∀ x ∈ s, c x = 1 := by
  have hb (i : Fin 16) : 1 + i.val * 1 ∈ Icc (1 : ℕ) 238 := by
    have hi := i.isLt
    change 1 ≤ 1 + i.val * 1 ∧ 1 + i.val * 1 ≤ 238
    omega
  have hblue (x : Icc (1 : ℕ) 238) : c x = 1 := by
    have hn : c x ≠ 0 := hred x
    apply Fin.ext
    have hv := (c x).isLt
    have hn' : (c x).val ≠ 0 := fun he => hn (Fin.ext he)
    change (c x).val = 1
    omega
  simpa using R_Green14_W_3_16_R3.progression_finset (by decide : 0 < (1 : ℕ)) hb c 1
    (fun i => hblue _)

/-- Membership of `238` in the guarantee set gives `H2` outright. -/
theorem green14_w316_solution_of_guarantee
    (h : 238 ∈ Green14.mixedMonoAPGuaranteeSet 3 16) :
    R_Green14_W_3_16_R3.H2 := by
  intro c _
  exact h c

/-- `H2` together with the imported `H1` gives membership of `238` in the
guarantee set. -/
theorem green14_w316_guarantee_of_solution (h2 : R_Green14_W_3_16_R3.H2) :
    238 ∈ Green14.mixedMonoAPGuaranteeSet 3 16 := by
  intro c
  by_cases hp : ∃ p : ℕ, 0 < p ∧ p ≤ 79 ∧
      ∀ x y : Icc (1 : ℕ) 238, y.val = x.val + p → c y = c x
  · exact R_Green14_W_3_16_R3.periodic_case c hp
  · exact h2 c hp

/-- Aperiodic upper bound.  Only the easy case (no red point) is proved; the
case with a red point is the finite core `W(3,16) = 238` and is left as the
single remaining goal `238 ∈ Green14.mixedMonoAPGuaranteeSet 3 16`. -/
theorem solution : R_Green14_W_3_16_R3.H2 := by
  intro c hper
  by_cases hred : ∃ x : Icc (1 : ℕ) 238, c x = 0
  · exact green14_w316_solution_of_guarantee ?_ c hper
  · right
    exact green14_w316_blue_progression_of_no_red c (fun x h => hred ⟨x, h⟩)

end OMA
