import OMAStatements.S_mo_331545
import Mathlib.Tactic

namespace OMA

/-- The set `slopes A B C` is exactly the solution set of `A * x ^ 2 + B * x + C = 0`. -/
private lemma slopes_spec (A B C x : ℝ) :
    A * x ^ 2 + B * x + C = 0 ↔ x ∈ S_mo_331545.slopes A B C := by
  unfold S_mo_331545.slopes
  by_cases hA : A = 0
  · rw [if_pos hA]
    by_cases hB : B = 0
    · rw [if_pos hB]
      by_cases hC : C = 0
      · rw [if_pos hC]
        simp [hA, hB, hC]
      · rw [if_neg hC]
        simp [hA, hB, hC]
    · rw [if_neg hB]
      simp only [hA, zero_mul, zero_add, Set.mem_singleton_iff]
      constructor
      · intro h
        rw [eq_div_iff hB]
        linarith
      · intro h
        have h' : x * B = -C := (eq_div_iff hB).mp h
        linarith
  · rw [if_neg hA]
    by_cases hD : 0 ≤ discrim A B C
    · rw [if_pos hD]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have hsqrt : discrim A B C = Real.sqrt (discrim A B C) * Real.sqrt (discrim A B C) := by
        rw [← pow_two, Real.sq_sqrt hD]
      haveI : NeZero (2 : ℝ) := ⟨by norm_num⟩
      rw [pow_two]
      exact quadratic_eq_zero_iff hA hsqrt x
    · rw [if_neg hD]
      simp only [Set.mem_empty_iff_false]
      rw [pow_two]
      constructor
      · intro h
        exact quadratic_ne_zero_of_discrim_ne_sq
          (fun s hs => hD (by rw [hs]; exact sq_nonneg s)) x h
      · intro h
        exact h.elim

/-- The centered three-point step, written with the explicit grid expressions. -/
private theorem transport (a b c d e f h prev u next : ℝ) (hh : 0 < h) :
    a * ((next - prev) / (2 * h)) ^ 2
        + b * ((next - prev) / (2 * h)) * ((next - 2 * u + prev) / h ^ 2)
        + c * u + d * ((next - prev) / (2 * h)) + e * u ^ 2 + f = 0 ↔
      ∃ s ∈ S_mo_331545.slopes (a + 2 * b / h) (d + 2 * b * (prev - u) / h ^ 2)
        (c * u + e * u ^ 2 + f), next = prev + 2 * h * s := by
  have hh0 : h ≠ 0 := hh.ne'
  set v := (next - prev) / (2 * h) with hv
  set w := (next - 2 * u + prev) / h ^ 2 with hw
  have hnext : next = prev + 2 * h * v := by
    have h2h : 2 * h ≠ 0 := mul_ne_zero (by norm_num) hh0
    have hstep : v * (2 * h) = next - prev := by
      rw [hv]
      exact div_mul_cancel₀ (next - prev) h2h
    linarith
  have hw' : w = 2 * v / h + 2 * (prev - u) / h ^ 2 := by
    rw [hw, hnext]
    field_simp <;> ring
  have hmain :
      a * v ^ 2 + b * v * w + c * u + d * v + e * u ^ 2 + f
        = (a + 2 * b / h) * v ^ 2 + (d + 2 * b * (prev - u) / h ^ 2) * v
          + (c * u + e * u ^ 2 + f) := by
    rw [hw']
    ring
  rw [hmain]
  have hright :
      (∃ s ∈ S_mo_331545.slopes (a + 2 * b / h) (d + 2 * b * (prev - u) / h ^ 2)
          (c * u + e * u ^ 2 + f), next = prev + 2 * h * s)
        ↔ v ∈ S_mo_331545.slopes (a + 2 * b / h) (d + 2 * b * (prev - u) / h ^ 2)
          (c * u + e * u ^ 2 + f) := by
    constructor
    · rintro ⟨s, hs, hsv⟩
      have h2 : 2 * h * s = 2 * h * v := by linarith
      have hsv' : s = v := mul_left_cancel₀ (mul_ne_zero (by norm_num) hh0) h2
      rw [hsv'] at hs
      exact hs
    · rintro hv'
      exact ⟨v, hv', hnext⟩
  rw [hright]
  exact slopes_spec (a + 2 * b / h) (d + 2 * b * (prev - u) / h ^ 2)
    (c * u + e * u ^ 2 + f) v

theorem solution : type_of% @OMA.S_mo_331545.main := by
  intro a b c d e f h prev u next hh
  dsimp only
  exact transport a b c d e f h prev u next hh

end OMA
