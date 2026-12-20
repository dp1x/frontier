import OMAReductions.R_Green14_W_3_19_R3

/-!
# Attempt at `OMA.R_Green14_W_3_19_R3.H1`

Status: **stopped**. `H1` (source `Green14.W_3_19.R3.lean`, lines 31-35) is a
`def ... : Prop`, so `type_of% @OMA.R_Green14_W_3_19_R3.H1` is literally
`Prop` and the meaningful deliverable statement is the proposition itself
(`#oma_guard proof OMA.solution OMA.R_Green14_W_3_19_R3.H1`, without `@`).

No proof of `H1` is submitted. Back-translation: for every two-colouring `w`
of the 348 sites `0,…,347`, if there is no red 3-term progression and every
19-term progression contains a red site, then no red site has index
`≡ 6 (mod 19)`. Since `348 = 18·19 + 6`, this is a classification statement
about the extremal colourings of `W(3,19) = 349`.

The source file proves its hard boards only by machine certificates
(`certificate_sound` plus `decide +kernel` traces), and all of its other
machinery (`interior_mask_cover`, `six_boards`, `main`) takes `H1` itself as
an input, so it cannot be reused to prove `H1`. See `notes.md`.

The lemma below is the only unconditional structural fact I could isolate:
a red site of residue 6 in a 348-window normalizes, by a shift that preserves
both avoidance conditions, to the site 6 of a shorter window.
-/

namespace OMA.green_w319_r3_h1_attempt

open OMA.R_Green14_W_3_19_R3

/-- Shifting by `19 * (i / 19)` moves a red site `i` with `i % 19 = 6` to the
site `6` of a window of length `348 - 19 * (i / 19)` (between 25 and 348),
preserving the absence of red 3-term progressions and the presence of a red in
every 19-term progression. -/
theorem shift_class6 {w : ℕ → Bool}
    (hA : ∀ a d : ℕ, 0<d → a+2*d<348 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true))
    (hB : ∀ a d : ℕ, 0<d → a+18*d<348 → ∃ t : Fin 19, w (a+t.val*d)=true)
    {i : ℕ} (hi : i<348) (h6 : i%19=6) (hred : w i=true) :
    ∃ j : ℕ, j ≤ 17 ∧ w (19*j+6) = true ∧
      (∀ a d : ℕ, 0<d → a+2*d < 348-19*j →
        ¬(w (19*j+a)=true ∧ w (19*j+(a+d))=true ∧ w (19*j+(a+2*d))=true)) ∧
      (∀ a d : ℕ, 0<d → a+18*d < 348-19*j →
        ∃ t : Fin 19, w (19*j+(a+t.val*d))=true) := by
  have hile : 6 + 19*(i/19) = i := by
    have h := Nat.mod_add_div i 19
    rw [h6] at h
    exact h
  obtain ⟨h1, h2⟩ :=
    shift_window (N:=348) (K:=348-19*(i/19)) (s:=19*(i/19)) (r:=w) (by omega) hA hB
  refine ⟨i/19, by omega, ?_, h1, h2⟩
  rw [Nat.add_comm (19*(i/19)) 6, hile]
  exact hred

end OMA.green_w319_r3_h1_attempt
