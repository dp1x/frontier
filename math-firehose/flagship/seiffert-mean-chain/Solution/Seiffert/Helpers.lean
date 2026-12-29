import Mathlib

open scoped BigOperators

noncomputable def smG (a b : ℝ) : ℝ := Real.sqrt (a * b)
noncomputable def smL (a b : ℝ) : ℝ := (b - a) / (Real.log b - Real.log a)
noncomputable def smP (a b : ℝ) : ℝ := (b - a) / (2 * Real.arcsin ((b - a) / (b + a)))
noncomputable def smA (a b : ℝ) : ℝ := (a + b) / 2
noncomputable def smT (a b : ℝ) : ℝ := (b - a) / (2 * Real.arctan ((b - a) / (b + a)))
noncomputable def smQ (a b : ℝ) : ℝ := Real.sqrt ((a ^ 2 + b ^ 2) / 2)

namespace Seiffert

lemma strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < f' x) :
    StrictMonoOn f (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hcont
  intro x hx
  rw [interior_Icc] at hx
  rw [(hd x hx).deriv]
  exact hpos x hx

lemma div_lt_div_iff_pos {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    a / c < b / d ↔ a * d < b * c := by
  rw [div_lt_iff₀ hc, div_mul_eq_mul_div, lt_div_iff₀ hd]

end Seiffert
