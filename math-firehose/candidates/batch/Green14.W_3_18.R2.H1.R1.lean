import OMAReductions.R_Green14_W_3_18_R2

/-!
# PROPOSAL: reduction `Green14.W_3_18.R2.H1.R1`

This is NOT the requested step proof of `Green14.W_3_18.R2.H1`; it is a
proposed further reduction of that step, in the shape of the platform's
`reductions/Green14.W_3_18.R2.H1.R1.lean` skeleton.

`H1` is the lower certificate (a reflection-symmetric avoiding colouring of
length 311) and `H2` is the upper obstruction (none of length 313).  A
centred window of a palindromic avoiding colouring is again one, so the two
extremal lengths give the complete odd spectrum: `Good n ↔ n ≤ 311`.

A 311-bit palindromic witness for `H1` is checked in
`Green14_W_3_18_R2_H1.backward-partial.lean` in this same directory.

UNVERIFIED: local Lean is disabled on this host; kernel checks run only in CI.
-/

namespace OMA.R_Green14_W_3_18_R2_H1_R1

/-- Existence of a reflection-symmetric avoiding colouring of length `n`. -/
def Good (n : Nat) : Prop :=
  ∃ c : Nat → Bool, (∀ x < n, c (n-1-x) = c x) ∧
    ∀ (b : Bool) (a d : Nat), 0 < d → a + ((if b then 18 else 3)-1)*d < n →
      ∃ t < (if b then 18 else 3), c (a+t*d) = b

/-- The lower certificate: a reflection-symmetric avoiding colouring at 311. -/
def H1 : Prop := Good 311

/-- The upper obstruction: no reflection-symmetric avoiding colouring at 313. -/
def H2 : Prop := ¬ Good 313

/-- A centred window of a palindromic avoiding colouring is again one.
Source: merged proof of `Green14.W_3_17.R2.H1`. -/
theorem restrict {n m s : Nat} (hs : m + 2 * s = n) (h : Good n) : Good m := by
  obtain ⟨c, hp, ha⟩ := h
  refine ⟨fun x => c (x + s), ?_, ?_⟩
  · intro x hx
    change c (m - 1 - x + s) = c (x + s)
    rw [show m - 1 - x + s = n - 1 - (x + s) by omega]
    exact hp _ (by omega)
  · intro b a d hd he
    obtain ⟨t, ht, hc⟩ := ha b (a + s) d hd (by omega)
    exact ⟨t, ht, by simpa only [Nat.add_right_comm a (t * d) s] using hc⟩

theorem main : H1 → H2 → OMA.R_Green14_W_3_18_R2.H1 := by
  intro h1 h2 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = 2*k+1 := ⟨n/2, by have := Nat.div_add_mod n 2; omega⟩
  constructor
  · intro hgood
    by_contra hlarge
    have hk : 156 ≤ k := by omega
    exact h2 (restrict (m := 313) (n := 2*k+1) (s := k-156) (by omega) hgood)
  · intro hsmall
    have hk : k ≤ 155 := by omega
    exact restrict (m := 2*k+1) (n := 311) (s := 155-k) (by omega) h1

end OMA.R_Green14_W_3_18_R2_H1_R1
