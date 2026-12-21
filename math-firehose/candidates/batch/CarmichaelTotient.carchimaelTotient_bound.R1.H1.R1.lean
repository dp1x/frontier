import OMAReductions.R_CarmichaelTotient_carchimaelTotient_bound_R1

/-!
# Reduction of `CarmichaelTotient.carchimaelTotient_bound.R1.H1`

The parent step is the Case-I statement of the parent reduction: every set
`S : Set ℕ` closed under `T ↦ 6 * ∏ q ∈ T, q + 1` and `T ↦ 12 * ∏ q ∈ T, q + 1`
(whenever the value is prime, for finite `T ⊆ S`) contains a finite `F ⊆ S`
with `10 ^ (10 ^ 10) ≤ 36 * ∏ p ∈ F, p ^ 2`.

The only content of such a statement is closure growth: every new prime
`p = c * ∏ q ∈ T, q + 1` satisfies `p ≥ 6 * P + 1` once `T` is the whole
current subset of product `P`, so `P ↦ P * p` at least squares the decimal
logarithm at each level. The final threshold on `∏ p` is about
`10 ^ (5 * 10 ^ 9)` (since `36 * (∏ p) ^ 2 = (6 * ∏ p) ^ 2`), i.e. roughly 33
doubling levels.

We split the growth at the intermediate threshold `10 ^ (10 ^ 5)`
(= `10 ^ 100000`, about 17 levels, near the halfway point of the ~33 levels):

* `H1` grows the closure to a finite subset of product at least `10 ^ (10 ^ 5)`;
* `H2` grows any finite subset of product at least `10 ^ (10 ^ 5)` inside a
  closed set up to the final bound.

Both halves are strictly weaker than the parent step: `H1` asks for a much
smaller product, and `H2` has the parent conclusion only under an extra
hypothesis. `main` is pure logic.
-/

namespace OMA.R_CarmichaelTotient_carchimaelTotient_bound_R1_H1_R1

open Nat

/-- Growth half: every set closed under the two prime-adjoining rules contains
a finite subset whose product is at least `10 ^ (10 ^ 5)`. -/
def H1 : Prop :=
  ∀ S : Set ℕ,
    (∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) →
      (6 * ∏ q ∈ T, q + 1).Prime → 6 * ∏ q ∈ T, q + 1 ∈ S) →
    (∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) →
      (12 * ∏ q ∈ T, q + 1).Prime → 12 * ∏ q ∈ T, q + 1 ∈ S) →
    ∃ F : Finset ℕ, (∀ p ∈ F, p ∈ S) ∧ 10 ^ (10 ^ 5) ≤ ∏ p ∈ F, p

/-- Tail half: inside a set closed under the two prime-adjoining rules, any
finite subset with product at least `10 ^ (10 ^ 5)` can be grown to the final
bound. -/
def H2 : Prop :=
  ∀ S : Set ℕ,
    (∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) →
      (6 * ∏ q ∈ T, q + 1).Prime → 6 * ∏ q ∈ T, q + 1 ∈ S) →
    (∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) →
      (12 * ∏ q ∈ T, q + 1).Prime → 12 * ∏ q ∈ T, q + 1 ∈ S) →
    ∀ F : Finset ℕ, (∀ p ∈ F, p ∈ S) → 10 ^ (10 ^ 5) ≤ ∏ p ∈ F, p →
      ∃ F' : Finset ℕ,
        (∀ p ∈ F', p ∈ S) ∧ 10 ^ (10 ^ 10) ≤ 36 * ∏ p ∈ F', p ^ 2

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_carchimaelTotient_bound_R1.H1 := by
  intro h1 h2 S h6 h12
  obtain ⟨F, hF, hprod⟩ := h1 S h6 h12
  exact h2 S h6 h12 F hF hprod

end OMA.R_CarmichaelTotient_carchimaelTotient_bound_R1_H1_R1
