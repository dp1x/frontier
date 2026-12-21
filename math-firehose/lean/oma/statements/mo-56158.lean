import Mathlib

/-!
The CM analogue of the two power bounds in the question. For CM extensions of fixed total degree, the relative class number is compared with the square root of the discriminant ratio, as in Louboutin's theorem quoted by Howe, Theorem 5.1.

Source: https://mathoverflow.net/questions/56158
Reference: https://ahl.centre-mersenne.org/item/10.5802/ahl.133.pdf#page=17
-/

namespace OMA.S_mo_56158

theorem main :
    ∀ (d : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (F K : Type) [Field F] [Field K] [NumberField F] [NumberField K]
        [NumberField.IsTotallyReal F] [NumberField.IsTotallyComplex K] [Algebra F K],
        Module.finrank F K = 2 → Module.finrank ℚ K = d →
        let D : ℝ := |(NumberField.discr K : ℝ) / (NumberField.discr F : ℝ)|
        let relativeClassNumber : ℝ := (NumberField.classNumber K : ℝ) / NumberField.classNumber F
        A * D ^ (1 / 2 - ε) ≤ relativeClassNumber ∧
          relativeClassNumber ≤ B * D ^ (1 / 2 + ε) := by
  sorry

end OMA.S_mo_56158
