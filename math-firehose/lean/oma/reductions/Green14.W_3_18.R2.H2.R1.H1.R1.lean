import OMAReductions.R_Green14_W_3_18_R2_H2_R1

/-!
# Size split of the blue-centre case of even palindromes of length 300

`H1` of the parent reduction asks to refute every palindromic colouring of length 300
(given by its first half `q`) with a blue centre pair, no red 3-AP and no blue 18-AP.
A search certificate for the whole case is too large for a single file, so the case is
split along the central sites `140, 141, 143, 144, 146, 147`, taken in this order:
the first red one among them (or none) selects the hypothesis. Each hypothesis has the
same conclusion as the parent step.
-/

namespace OMA.R_Green14_W_3_18_R2_H2_R1_H1_R1

/-- Site 140 or site 141 is red. -/
def H1 : Prop := ∀ q : Fin 150 → Bool,
  q 149 = false → (q 140 = true ∨ q 141 = true) →
  ∃ (b : Bool) (a d : Fin 300), 0 < d.val ∧
    a.val + ((if b then 18 else 3)-1)*d.val < 300 ∧
    ∀ t : Fin (if b then 18 else 3),
      q (Fin.ofNat 150 (min (a.val+t.val*d.val) (299-(a.val+t.val*d.val)))) ≠ b

/-- Sites 140 and 141 are blue, and site 143 or site 144 is red. -/
def H2 : Prop := ∀ q : Fin 150 → Bool,
  q 149 = false → q 140 = false → q 141 = false → (q 143 = true ∨ q 144 = true) →
  ∃ (b : Bool) (a d : Fin 300), 0 < d.val ∧
    a.val + ((if b then 18 else 3)-1)*d.val < 300 ∧
    ∀ t : Fin (if b then 18 else 3),
      q (Fin.ofNat 150 (min (a.val+t.val*d.val) (299-(a.val+t.val*d.val)))) ≠ b

/-- Sites 140, 141, 143, 144 are blue, and site 146 or site 147 is red. -/
def H3 : Prop := ∀ q : Fin 150 → Bool,
  q 149 = false → q 140 = false → q 141 = false → q 143 = false → q 144 = false →
  (q 146 = true ∨ q 147 = true) →
  ∃ (b : Bool) (a d : Fin 300), 0 < d.val ∧
    a.val + ((if b then 18 else 3)-1)*d.val < 300 ∧
    ∀ t : Fin (if b then 18 else 3),
      q (Fin.ofNat 150 (min (a.val+t.val*d.val) (299-(a.val+t.val*d.val)))) ≠ b

/-- Sites 140, 141, 143, 144, 146, 147 are all blue. -/
def H4 : Prop := ∀ q : Fin 150 → Bool,
  q 149 = false → q 140 = false → q 141 = false → q 143 = false → q 144 = false →
  q 146 = false → q 147 = false →
  ∃ (b : Bool) (a d : Fin 300), 0 < d.val ∧
    a.val + ((if b then 18 else 3)-1)*d.val < 300 ∧
    ∀ t : Fin (if b then 18 else 3),
      q (Fin.ofNat 150 (min (a.val+t.val*d.val) (299-(a.val+t.val*d.val)))) ≠ b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_18_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4 q c149 _
  cases e140 : q 140
  · cases e141 : q 141
    · cases e143 : q 143
      · cases e144 : q 144
        · cases e146 : q 146
          · cases e147 : q 147
            · exact h4 q c149 e140 e141 e143 e144 e146 e147
            · exact h3 q c149 e140 e141 e143 e144 (Or.inr e147)
          · exact h3 q c149 e140 e141 e143 e144 (Or.inl e146)
        · exact h2 q c149 e140 e141 (Or.inr e144)
      · exact h2 q c149 e140 e141 (Or.inl e143)
    · exact h1 q c149 (Or.inr e141)
  · exact h1 q c149 (Or.inl e140)

end OMA.R_Green14_W_3_18_R2_H2_R1_H1_R1
