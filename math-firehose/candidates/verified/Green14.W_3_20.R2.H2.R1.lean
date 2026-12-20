import OMAReductions.R_Green14_W_3_20_R2

-- Reduction Green14.W_3_20.R2.H2.R1 of step Green14.W_3_20.R2.H2
-- Credit: @opencode

/-!
# Position split for the nineteen-term witness of `W(3, 20)`

The step asks: a colouring of `{1, ..., 389}` (colour `1` is blue) that carries a
blue 19-term progression inside `{1, ..., 349}` has either a red 3-term
progression or a blue 20-term progression.

If the witness is `{a, a+d, ..., a+18d}` then `d <= 19` (as `a + 18*d <= 349`)
and the forward continuation `{a, ..., a+19d}` already lies in
`{1, ..., 349 + 19} = {1, ..., 368}`.  So a 20-term progression containing the
witness always exists on the board, and the only question is whether one exists
inside the certified window `{1, ..., 349}`:

* `H1` is the case where the witness is contained in a 20-term progression that
  stays inside `{1, ..., 349}`;
* `H2` is the complementary case, where no such progression exists.  There the
  witness is pinned at the boundary: with `s = {a, ..., a+18d}` one has
  `349 < a + 19*d` and `a <= d`, and together with `a + 18*d <= 349` this forces
  `d = 18` and `8 <= a <= 18`, or `d = 19` and `1 <= a <= 7` (18 positions).

Neither hypothesis mentions the step, `main`, or the other hypothesis, and each
is strictly weaker than the step (it keeps one extra assumption).  `main` is
only the case distinction.
-/

namespace OMA.R_Green14_W_3_20_R2_H2_R1

open Set

/-- Interior case: the 19-term progression of ones is contained in a 20-term
progression that stays inside `{1, ..., 349}`. -/
def H1 : Prop :=
  ∀ (c : Icc 1 (389 : ℕ) → Fin 2) (s : Finset (Icc 1 (389 : ℕ))),
    ({(n : ℕ) | n ∈ s}).IsAPOfLength 19 →
    (∀ x ∈ s, x.val ≤ 349) →
    (∀ x ∈ s, c x = 1) →
    (∃ t : Finset (Icc 1 (389 : ℕ)), ({(n : ℕ) | n ∈ t}).IsAPOfLength 20 ∧
      s ⊆ t ∧ ∀ x ∈ t, x.val ≤ 349) →
    (∃ s : Finset (Icc 1 (389 : ℕ)), ({(n : ℕ) | n ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = 0) ∨
    (∃ s : Finset (Icc 1 (389 : ℕ)), ({(n : ℕ) | n ∈ s}).IsAPOfLength 20 ∧ ∀ x ∈ s, c x = 1)

/-- Boundary case: no 20-term progression inside `{1, ..., 349}` contains the
19-term progression of ones. -/
def H2 : Prop :=
  ∀ (c : Icc 1 (389 : ℕ) → Fin 2) (s : Finset (Icc 1 (389 : ℕ))),
    ({(n : ℕ) | n ∈ s}).IsAPOfLength 19 →
    (∀ x ∈ s, x.val ≤ 349) →
    (∀ x ∈ s, c x = 1) →
    (¬ ∃ t : Finset (Icc 1 (389 : ℕ)), ({(n : ℕ) | n ∈ t}).IsAPOfLength 20 ∧
      s ⊆ t ∧ ∀ x ∈ t, x.val ≤ 349) →
    (∃ s : Finset (Icc 1 (389 : ℕ)), ({(n : ℕ) | n ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = 0) ∨
    (∃ s : Finset (Icc 1 (389 : ℕ)), ({(n : ℕ) | n ∈ s}).IsAPOfLength 20 ∧ ∀ x ∈ s, c x = 1)

theorem main : H1 → H2 → OMA.R_Green14_W_3_20_R2.H2 := by
  intro h1 h2 c hp
  obtain ⟨s, hs, hb⟩ := hp
  have hmax : ∀ x ∈ s, x.val ≤ 349 := fun x hx => (hb x hx).1
  have hc : ∀ x ∈ s, c x = 1 := fun x hx => (hb x hx).2
  by_cases ht : ∃ t : Finset (Icc 1 (389 : ℕ)), ({(n : ℕ) | n ∈ t}).IsAPOfLength 20 ∧
      s ⊆ t ∧ ∀ x ∈ t, x.val ≤ 349
  · exact h1 c s hs hmax hc ht
  · exact h2 c s hs hmax hc ht

end OMA.R_Green14_W_3_20_R2_H2_R1
