import OMAStatements.S_oeis_a238457

/-!
# Reduction of oeis-a238457 into four independent Sun sub-conjectures

Zhi-Wei Sun's conjecture in OEIS A238457 bundles five distinct claims about
primes near the partition numbers p(n) (A000041) and strict partition numbers
q(n) (A000009). This reduction splits them into four independent hypotheses:
* H1: existence of a prime in (p(n), p(n) + n] for all n > 0;
* H2: exact characterization of a(n) = 1 as n in {1, 2, 3, 4, 5, 30, 109};
* H3: existence of a prime in [p(n) - (n + 3), p(n)) for all n > 2;
* H4: the two analogous prime-window claims around the strict partition
  numbers q(n) (A000009).

Each hypothesis is strictly weaker than the target and independent of the others;
main simply reassembles the conjunction.
-/

namespace OMA.R_oeis_a238457_R1

open OMA.S_oeis_a238457

/-- Existence of a prime p(n) + k with 0 < k <= n for every n > 0. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 0 < a n

/-- Exact uniqueness characterization: for n > 0, a(n) = 1 iff
n belongs to {1, 2, 3, 4, 5, 30, 109}. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (a n = 1 ↔ n ∈ ({1, 2, 3, 4, 5, 30, 109} : Finset ℕ))

/-- Existence of a prime p(n) - k with 0 < k <= n + 3 for every n > 2. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ k, 0 < k ∧ k ≤ n + 3 ∧ (p n - k).Prime

/-- Existence of primes q(n) + k (n > 0) and q(n) - k (n > 4) with 0 < k <= n. -/
def H4 : Prop :=
  (∀ n : ℕ, 0 < n → ∃ k, 0 < k ∧ k ≤ n ∧ (q n + k).Prime) ∧
  (∀ n : ℕ, 4 < n → ∃ k, 0 < k ∧ k ≤ n ∧ (q n - k).Prime)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a238457.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4.1, h4.2⟩

end OMA.R_oeis_a238457_R1
