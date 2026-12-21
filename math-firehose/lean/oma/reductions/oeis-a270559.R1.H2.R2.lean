import OMAReductions.R_oeis_a270559_R1

-- Reduction oeis-a270559.R1.H2.R2 of step oeis-a270559.R1.H2
-- Credit: @Genovia35
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# A270559: from a representation to a condition on prime factors

The step asks, for every `n > 300`, for `x ≠ 0`, `y` and `z > 0` with
`n = x^4 + x^3 + y^2 + z(z+1)/2`.

Put `m = n - x^4 - x^3`. Then `m = y^2 + z(z+1)/2` is the same as `8m + 1 = (2z+1)^2 + 2(2y)^2`,
so the question is which numbers `8m + 1` are of the form `a^2 + 2b^2` with `a ≥ 3`
(`a = 1` is `z = 0`, which is excluded). This file separates the two parts.

* `H1` is the classical description of the form `a^2 + 2b^2`, with the case `a = 1` set apart:
  an odd `N > 1` in which every prime `≡ 5, 7 (mod 8)` occurs to an even power is `a^2 + 2b^2`
  with `a ≥ 3`, unless `N` is a prime of the form `1 + 2b^2`. It contains no unknown: primes
  `≡ 1, 3 (mod 8)` are of this form, the form is multiplicative, and for composite `N` the two
  products of two representations cannot both have `a = 1`.
* `H2` is what is left of the conjecture: for `n > 300` some `x ≠ 0` with `m = n - x^4 - x^3 > 0`
  such that every prime `≡ 5, 7 (mod 8)` divides `8m + 1` to an even power, and `8m + 1` is not a
  prime with `m` a square. No representation is asked for, and for a given `n` it is a finite
  check of factorizations.

Nothing is lost: by the converse of `H1` the hypothesis `H2` is equivalent to the step. In exact
arithmetic `H1` and its converse hold for all odd `N < 200000`, and `H2` for `300 < n ≤ 300000`.
The plainer condition "`m` is not a square" would be false at `n = 5433`.
-/

namespace OMA.R_oeis_a270559_R1_H2_R2

/-- The form `a^2 + 2b^2` with `a ≥ 3`, for odd numbers. -/
def H1 : Prop :=
  ∀ N : ℕ, 1 < N → N % 2 = 1 →
    (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (N.factorization p)) →
    (N.Prime → ∀ b : ℕ, N ≠ 1 + 2 * b ^ 2) →
    ∃ a b : ℕ, 3 ≤ a ∧ N = a ^ 2 + 2 * b ^ 2

/-- The tail of the conjecture as a condition on the prime factors of `8m + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    ∃ x : ℤ, x ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (m : ℤ) ∧
      (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((8 * m + 1).factorization p)) ∧
      ((8 * m + 1).Prime → ¬ IsSquare m)

/-- `8m + 1 = a^2 + 2b^2` with `a ≥ 3` gives `m = y^2 + z(z+1)/2` with `z > 0`. -/
theorem square_add_triangular {m a b : ℕ} (ha : 3 ≤ a) (h : 8 * m + 1 = a ^ 2 + 2 * b ^ 2) :
    ∃ y z : ℕ, 0 < z ∧ m = y ^ 2 + z * (z + 1) / 2 := by
  obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' a
  · exfalso
    have h2 : 8 * m + 1 = 2 * (2 * c ^ 2 + b ^ 2) := by rw [h]; ring
    omega
  · obtain ⟨t, ht⟩ := Nat.even_mul_succ_self c
    have h1 : 8 * t + 2 * b ^ 2 = 8 * m := by nlinarith [h, ht]
    have hb : Even (b ^ 2) := ⟨2 * m - 2 * t, by omega⟩
    obtain ⟨y, rfl⟩ := (Nat.even_pow.mp hb).1
    have hdiv : c * (c + 1) / 2 = t := by omega
    refine ⟨y, c, by omega, ?_⟩
    rw [hdiv]
    nlinarith [h1]

theorem main : H1 → H2 → OMA.R_oeis_a270559_R1.H2 := by
  intro h1 h2 n hn _
  obtain ⟨x, hx, m, hm, hnm, hfac, hsq⟩ := h2 n hn
  have hnot : (8 * m + 1).Prime → ∀ b : ℕ, 8 * m + 1 ≠ 1 + 2 * b ^ 2 := by
    intro hp b hb
    have hb2 : Even (b ^ 2) := ⟨2 * m, by omega⟩
    obtain ⟨d, rfl⟩ := (Nat.even_pow.mp hb2).1
    exact hsq hp ⟨d, by nlinarith [hb]⟩
  obtain ⟨a, b, ha, hab⟩ := h1 (8 * m + 1) (by omega) (by omega) hfac hnot
  obtain ⟨y, z, hz, hmyz⟩ := square_add_triangular ha hab
  refine ⟨x, hx, y, z, hz, ?_⟩
  rw [hnm, hmyz]
  push_cast
  ring

end OMA.R_oeis_a270559_R1_H2_R2
