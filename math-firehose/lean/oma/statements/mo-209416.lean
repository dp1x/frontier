import Mathlib

/-!
Source: https://mathoverflow.net/questions/209416

The question asks about bounds for prime Weyl sums, especially for ninth powers away
from rationals with small denominators. The ninth-power case of Kumchev and Wooley's
Lemma 2.2 gives an unconditional bound together with an estimate near those rationals.
The value σ₉ is from their Table 2. See https://arxiv.org/abs/1510.00982.
-/

namespace OMA.S_mo_209416

open scoped BigOperators

noncomputable def ninthPrimeWeylSum (x α : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Ioc (Nat.floor x) (Nat.floor (2 * x))).filter Nat.Prime,
    Complex.exp (((2 * Real.pi * α * (p : ℝ) ^ (9 : ℕ) : ℝ) : ℂ) * Complex.I)

noncomputable def σ₉ : ℝ := 1 / 107.396

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x P α : ℝ, 2 ≤ x → x ^ (2 * σ₉ / 3) ≤ P → P ≤ x ^ (9 / 20 : ℝ) →
        ‖ninthPrimeWeylSum x α‖ ≤ C * x ^ (1 - σ₉ / 3 + ε) ∨
        ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ (q : ℝ) ≤ P ∧ Int.gcd a (q : ℤ) = 1 ∧
          |(q : ℝ) * α - (a : ℝ)| ≤ P * x ^ (-9 : ℝ) ∧
          ‖ninthPrimeWeylSum x α‖ ≤
            C * x ^ (1 + ε) / Real.sqrt ((q : ℝ) + x ^ (9 : ℕ) * |(q : ℝ) * α - (a : ℝ)|) := by
  sorry

end OMA.S_mo_209416
