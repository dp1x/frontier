import OMAReductions.R_PartitionParity_subbarao_odd_R2

/-!
# The 6-smooth case of Radu's existence theorem

The target `OMA.R_PartitionParity_subbarao_odd_R2.H1` is Radu's Theorem 1.3 for `λ = 2`
in the case of a 6-smooth modulus `2 ^ A * 3 ^ B` (`3 ≤ A`, `1 ≤ B`): every residue class
modulo `2 ^ A * 3 ^ B` contains `n` with `Odd (Nat.partitionNumber n)`.

This file splits the target along the proof of Radu, J. Reine Angew. Math. 672 (2012),
161-175:

* `H1` is the propagation step (28) in the proof of Radu's Lemma 5.5, specialized to
  `Q = 1`: if every value of `p` on one class modulo `2 ^ a * 3 ^ b` is even, then every
  value on each shifted class `t + l` (`l < 2 ^ a * 3 ^ b`) is even as well.  This is
  where the modular forms on `Γ₁ (2 ^ a * 3 ^ b)` enter (Radu's Theorem 4.2 and
  Theorem 5.4, the latter resting on Deligne-Rapoport).
* `H2` is the odd half of Kolberg's theorem: odd partition values are unbounded.

`main` is Radu's argument for `λ = 2` and `Q = 1`: a counterexample class forces `p` to be
even on the whole tail above `r₀`, while `H2` produces an odd value on that tail.
-/

namespace OMA.R_PartitionParity_subbarao_odd_R2_H1_R1

/-- Propagation of even partition values along shifts of the residue class inside a
6-smooth modulus (Radu 2012, equation (28) in the proof of Lemma 5.5, with `Q = 1`):
if all values of `p` on the progression `t` modulo `2 ^ a * 3 ^ b` are even, then all
values on the progression `t + l` are even, for every `l < 2 ^ a * 3 ^ b`. -/
def H1 : Prop :=
  ∀ (a b t l : ℕ), t < 2 ^ a * 3 ^ b → l < 2 ^ a * 3 ^ b →
    (∀ n : ℕ, ¬ Odd (Nat.partitionNumber (2 ^ a * 3 ^ b * n + t))) →
    ∀ n : ℕ, ¬ Odd (Nat.partitionNumber (2 ^ a * 3 ^ b * n + t + l))

/-- Odd partition values are unbounded (the odd half of Kolberg's theorem). -/
def H2 : Prop :=
  ∀ t : ℕ, ∃ n : ℕ, t ≤ n ∧ Odd (Nat.partitionNumber n)

/-- Radu's Theorem 1.3 for `λ = 2` on a 6-smooth modulus, from the propagation step
`H1` and parity infinitude `H2`. -/
theorem main : H1 → H2 → OMA.R_PartitionParity_subbarao_odd_R2.H1 := by
  intro h1 h2 A B r0 hA hB hr0
  by_contra h
  have hzero : ∀ n : ℕ, ¬ Odd (Nat.partitionNumber (2 ^ A * 3 ^ B * n + r0)) := by
    intro n ho
    have hmod : 2 ^ A * 3 ^ B * n + r0 ≡ r0 [MOD 2 ^ A * 3 ^ B] := by
      show (2 ^ A * 3 ^ B * n + r0) % (2 ^ A * 3 ^ B) = r0 % (2 ^ A * 3 ^ B)
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0]
    exact h ⟨2 ^ A * 3 ^ B * n + r0, hmod, ho⟩
  obtain ⟨m, hmr, hmo⟩ := h2 r0
  have hM : 0 < 2 ^ A * 3 ^ B := lt_of_le_of_lt (Nat.zero_le r0) hr0
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hmr
  let k := c / (2 ^ A * 3 ^ B)
  let l := c % (2 ^ A * 3 ^ B)
  have hl : l < 2 ^ A * 3 ^ B := Nat.mod_lt _ hM
  have hm : r0 + c = 2 ^ A * 3 ^ B * k + r0 + l := by
    have hdm : l + 2 ^ A * 3 ^ B * k = c := Nat.mod_add_div c (2 ^ A * 3 ^ B)
    omega
  have hk : ¬ Odd (Nat.partitionNumber (2 ^ A * 3 ^ B * k + r0 + l)) :=
    h1 A B r0 l hr0 hl hzero k
  rw [hm] at hmo
  exact hk hmo

end OMA.R_PartitionParity_subbarao_odd_R2_H1_R1
