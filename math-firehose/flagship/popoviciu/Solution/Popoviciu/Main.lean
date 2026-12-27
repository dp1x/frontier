import Mathlib
import Solution.Popoviciu.General

open scoped BigOperators

lemma popoviciu_three {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    (x y z : ℝ) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
      f x + f y + f z + 3 * f ((x + y + z) / 3) := by
  classical
  let v : Fin 3 → ℝ := ![x, y, z]
  have hv_mem : ∀ i : Fin 3, v i ∈ s := by
    intro i
    fin_cases i <;> simp [v, hx, hy, hz]
  have hsum_v : ∑ j : Fin 3, v j = x + y + z := by
    rw [Fin.sum_univ_three]
    norm_num [v]
    ring
  have h0 : v 0 = x := by simp [v]
  have h1 : v 1 = y := by simp [v]
  have h2 : v 2 = z := by simp [v]
  have h := popoviciu_general hf (n := 3) (by norm_num) v hv_mem
  rw [hsum_v] at h
  have hL : ∑ i : Fin 3, f ((x + y + z - v i) / ((3 : ℝ) - 1)) =
      f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2) := by
    rw [Fin.sum_univ_three, h0, h1, h2]
    have e0 : (x + y + z - x) / ((3 : ℝ) - 1) = (y + z) / 2 := by norm_num; ring
    have e1 : (x + y + z - y) / ((3 : ℝ) - 1) = (z + x) / 2 := by norm_num; ring
    have e2 : (x + y + z - z) / ((3 : ℝ) - 1) = (x + y) / 2 := by norm_num; ring
    rw [e0, e1, e2]
    ring
  have hR : ∑ i : Fin 3, f (v i) = f x + f y + f z := by
    rw [Fin.sum_univ_three, h0, h1, h2]
  rw [hL, hR] at h
  norm_num at h
  exact h

theorem popoviciu_inequality_aux {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) :
    (∀ {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ), (∀ i, x i ∈ s) →
      let S : ℝ := ∑ i : Fin n, x i
      ((n : ℝ) - 1) * ∑ i : Fin n, f ((S - x i) / ((n : ℝ) - 1)) ≤
        (∑ i : Fin n, f (x i)) + ((n : ℝ) * ((n : ℝ) - 2)) * f (S / (n : ℝ))) ∧
    (∀ x y z : ℝ, x ∈ s → y ∈ s → z ∈ s →
      2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
        f x + f y + f z + 3 * f ((x + y + z) / 3)) := by
  constructor
  · intro n hn x hx
    dsimp only
    exact popoviciu_general hf hn x hx
  · exact popoviciu_three hf
