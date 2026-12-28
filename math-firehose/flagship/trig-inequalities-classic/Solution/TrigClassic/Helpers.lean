import Mathlib

open scoped BigOperators

namespace TrigClassic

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

lemma pos_Ioo_of_hasDerivAt_pos {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hcont : ContinuousOn f (Set.Icc 0 b))
    (hd : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo 0 b, 0 < f' x)
    (h0 : f 0 = 0) :
    ∀ x ∈ Set.Ioo 0 b, 0 < f x := by
  have hmono := strictMonoOn_of_hasDerivAt_pos hcont hd hpos
  intro x hx
  have hlt : f 0 < f x :=
    hmono ⟨le_rfl, le_of_lt hb⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hx.1
  linarith

lemma nonneg_Ici_of_deriv_nonneg {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 0))
    (hdiff : DifferentiableOn ℝ f (interior (Set.Ici 0)))
    (hderiv : ∀ x ∈ interior (Set.Ici 0), 0 ≤ deriv f x)
    (h0 : 0 ≤ f 0) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hderiv
  intro x hx
  have hle : f 0 ≤ f x :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  linarith

lemma div_le_div_iff_pos {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    a / c ≤ b / d ↔ a * d ≤ b * c := by
  rw [div_le_iff₀ hc, div_mul_eq_mul_div, le_div_iff₀ hd]

end TrigClassic
