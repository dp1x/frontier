import Solution.Petrovic.Helpers

open scoped BigOperators

namespace Petrovic

theorem petrovic_convex_part {s : Set ℝ} {f : ℝ → ℝ} :
    ConvexOn ℝ s f → (0 : ℝ) ∈ s →
      (∀ {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ),
        (∀ i, 0 ≤ x i) → (∑ i : Fin n, x i) ∈ s →
        ∑ i : Fin n, f (x i) ≤ f (∑ i : Fin n, x i) + ((n : ℝ) - 1) * f 0) ∧
      (∀ {n : ℕ} (hn : 1 ≤ n) (p x : Fin n → ℝ),
        (∀ i, 1 ≤ p i) → (∀ i, 0 ≤ x i) → (∑ i : Fin n, p i * x i) ∈ s →
        ∑ i : Fin n, p i * f (x i) ≤
          f (∑ i : Fin n, p i * x i) + ((∑ i : Fin n, p i) - 1) * f 0) ∧
      (f 0 ≤ 0 → ∀ {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ),
        (∀ i, 0 ≤ x i) → (∑ i : Fin n, x i) ∈ s →
        ∑ i : Fin n, f (x i) ≤ f (∑ i : Fin n, x i)) := by
  intro hf h0
  constructor
  · intro n hn x hx hS
    have hS1 : (∑ i : Fin n, (1 : ℝ) * x i) ∈ s := by simpa using hS
    have h := petrovic_weighted hf h0 hn (fun _ : Fin n => (1 : ℝ)) x
      (fun _ => le_rfl) hx hS1
    simpa [sum_one_fin n] using h
  constructor
  · intro n hn p x hp hx hS
    exact petrovic_weighted hf h0 hn p x hp hx hS
  · intro hf0 n hn x hx hS
    have hS1 : (∑ i : Fin n, (1 : ℝ) * x i) ∈ s := by simpa using hS
    have hbase := petrovic_weighted hf h0 hn (fun _ : Fin n => (1 : ℝ)) x
      (fun _ => le_rfl) hx hS1
    have hstd : ∑ i : Fin n, f (x i) ≤
        f (∑ i : Fin n, x i) + ((n : ℝ) - 1) * f 0 := by
      simpa [sum_one_fin n] using hbase
    have hnonneg : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
    have hmul : ((n : ℝ) - 1) * f 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnonneg hf0
    linarith

end Petrovic
