import OMAReductions.R_Green14_W_3_19_R3

/-- Reduction Green14.W_3_19.R3.H2.R1 of step Green14.W_3_19.R3.H2 -/

/-!
# The seven forbidden residue pairs of `W(3,19)`, split by the first residue

The step `Green14.W_3_19.R3.H2` asks: in a 348-site word `w` with no red 3-term
progression (`w = true` is red) and no blue 19-term progression (every 19-AP
contains a red), the set of residues mod 19 carrying a red site never contains
one of the seven pairs `(8,9), (8,11), (8,13), (8,14), (8,15), (11,9), (11,13)`.

The `∀ x y` conclusion is exactly the conjunction of the seven concrete
exclusions: the reverse direction is the case check that `x ∈ {8, 11}` and the
listed second residues are the only pairs in the predicate (this equivalence was
checked in the phase-12 attempt `math-firehose/salvo/phase12/green-w319-r3-h2`).
This file splits the conjunction by the first residue:

* `H1` is the five exclusions with `x = 8`;
* `H2` is the two exclusions with `x = 11`.

Each is a strict part of the parent conclusion (same avoidance hypotheses, one
group of pairs only), and neither mentions the other, the step, or `main`.
`main` is the grouping.
-/

namespace OMA.R_Green14_W_3_19_R3_H2_R1

/-- Avoidance of a red three-term progression in the 348-site word. -/
def no3 (w : ℕ → Bool) : Prop :=
  ∀ a d : ℕ, 0 < d → a + 2 * d < 348 →
    ¬ (w a = true ∧ w (a + d) = true ∧ w (a + 2 * d) = true)

/-- Every 19-term progression in the 348-site word contains a red site. -/
def hit19 (w : ℕ → Bool) : Prop :=
  ∀ a d : ℕ, 0 < d → a + 18 * d < 348 → ∃ t : Fin 19, w (a + t.val * d) = true

/-- Residue `k` mod 19 carries a red site of `w`. -/
def occupied (w : ℕ → Bool) (k : ℕ) : Prop :=
  ∃ i : ℕ, i < 348 ∧ w i = true ∧ i % 19 = k

/-- The five forbidden pairs whose first residue is 8. -/
def H1 : Prop :=
  ∀ w : ℕ → Bool, no3 w → hit19 w → ∀ y : ℕ, occupied w 8 → occupied w y →
    y ∉ ([9, 11, 13, 14, 15] : List ℕ)

/-- The two forbidden pairs whose first residue is 11. -/
def H2 : Prop :=
  ∀ w : ℕ → Bool, no3 w → hit19 w → ∀ y : ℕ, occupied w 11 → occupied w y →
    y ∉ ([9, 13] : List ℕ)

theorem main : H1 → H2 → OMA.R_Green14_W_3_19_R3.H2 := by
  intro h1 h2 w hn hh x y hx hy
  obtain ⟨i, hi, wi, rfl⟩ := hx
  obtain ⟨j, hj, wj, rfl⟩ := hy
  rintro (⟨hx8, hylist⟩ | ⟨hx11, hylist⟩)
  · exact h1 w hn hh (j % 19) ⟨i, hi, wi, hx8⟩ ⟨j, hj, wj, rfl⟩ hylist
  · exact h2 w hn hh (j % 19) ⟨i, hi, wi, hx11⟩ ⟨j, hj, wj, rfl⟩ hylist

end OMA.R_Green14_W_3_19_R3_H2_R1
