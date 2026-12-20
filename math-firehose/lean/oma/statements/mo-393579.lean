import Mathlib

/-!
# Prime counting in progressions with a scarce set of moduli

Source: https://mathoverflow.net/questions/393579 (Superguy)
Credit: @samuelkahessay

Use the main term y/(φ(q) log y) displayed in the question. This choice is
important. The classical estimates using Li(y)/φ(q) or π(y)/φ(q) have a
different centering.

Ask whether the error over arbitrary sets of at most K log log x moduli in
the stated range admits a uniform improvement to o(x / log^A x) for every
A > 0. The exponent B may depend on A. Giving each modulus its own choice
of reduced residue and real endpoint in [2,x], and requiring the bound for
every such choice, expresses the sum of the individual maximal errors.
The lower limit 2 is the usual convention for the prime counting function
in this estimate.
-/

namespace OMA.S_mo_393579
open Real Finset

noncomputable def count (y : ℝ) (q a : ℕ) : ℕ :=
  (⌊y⌋₊.primesLE.filter (fun p => p % q = a)).card

noncomputable def err (y : ℝ) (q a : ℕ) : ℝ :=
  |(count y q a : ℝ) - y / ((Nat.totient q : ℝ) * log y)|

theorem main : ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧
    ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ S : Finset ℕ, (S.card : ℝ) ≤ K * log (log x) →
      (∀ q ∈ S, 1 ≤ q ∧ (q : ℝ) ≤ Real.sqrt x * (log x) ^ (-B)) →
      ∀ (a : ℕ → ℕ) (y : ℕ → ℝ),
      (∀ q ∈ S, a q < q ∧ (a q).Coprime q ∧ 2 ≤ y q ∧ y q ≤ x) →
      ∑ q ∈ S, err (y q) q (a q) ≤ ε * x / (log x) ^ A := by
  sorry

end OMA.S_mo_393579
