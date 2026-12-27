import Mathlib

open scoped BigOperators

namespace Petrovic

lemma sum_one_fin (n : ℕ) : (∑ _i : Fin n, (1 : ℝ)) = (n : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

lemma petrovic_weighted {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    (h0 : (0 : ℝ) ∈ s) {n : ℕ} (hn : 1 ≤ n) (p x : Fin n → ℝ)
    (hp : ∀ i, 1 ≤ p i) (hx : ∀ i, 0 ≤ x i)
    (hS : (∑ i : Fin n, p i * x i) ∈ s) :
    ∑ i : Fin n, p i * f (x i) ≤
      f (∑ i : Fin n, p i * x i) + ((∑ i : Fin n, p i) - 1) * f 0 := by
  classical
  let S : ℝ := ∑ i : Fin n, p i * x i
  have hSdef : S = ∑ i : Fin n, p i * x i := rfl
  have hterm_nonneg : ∀ i : Fin n, 0 ≤ p i * x i := fun i =>
    mul_nonneg (le_trans zero_le_one (hp i)) (hx i)
  have hS_nonneg : 0 ≤ S := by
    rw [hSdef]
    exact Finset.sum_nonneg fun i _ => hterm_nonneg i
  have hS_mem : S ∈ s := by rwa [hSdef]
  by_cases hS0 : S = 0
  · have hsum0 : ∑ i : Fin n, p i * x i = 0 := by rwa [hSdef] at hS0
    have hterms :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm_nonneg i)).mp hsum0
    have hx0 : ∀ i : Fin n, x i = 0 := by
      intro i
      have hpi : p i * x i = 0 := hterms i (Finset.mem_univ i)
      have hpi_ne : p i ≠ 0 := ne_of_gt (by linarith [hp i])
      exact (mul_eq_zero.mp hpi).resolve_left hpi_ne
    have hL : ∑ i : Fin n, p i * f (x i) = (∑ i : Fin n, p i) * f 0 := by
      calc
        ∑ i : Fin n, p i * f (x i) = ∑ i : Fin n, p i * f 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hx0 i]
        _ = (∑ i : Fin n, p i) * f 0 := by rw [Finset.sum_mul]
    have hR : f S + ((∑ i : Fin n, p i) - 1) * f 0 = (∑ i : Fin n, p i) * f 0 := by
      rw [hS0]
      ring
    rw [hL, hR]
  · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    have hxi_le_S : ∀ i : Fin n, x i ≤ S := by
      intro i
      calc
        x i = 1 * x i := (one_mul _).symm
        _ ≤ p i * x i := mul_le_mul_of_nonneg_right (hp i) (hx i)
        _ ≤ ∑ j : Fin n, p j * x j :=
          Finset.single_le_sum (f := fun j : Fin n => p j * x j)
            (fun j _ => hterm_nonneg j) (Finset.mem_univ i)
        _ = S := hSdef.symm
    let t : Fin n → ℝ := fun i => x i / S
    have ht0 : ∀ i, 0 ≤ t i := fun i => div_nonneg (hx i) hSpos.le
    have ht_le_one : ∀ i, t i ≤ 1 := fun i => by
      dsimp [t]
      exact (div_le_one hSpos).mpr (hxi_le_S i)
    have ht1 : ∀ i, 0 ≤ 1 - t i := fun i => by linarith [ht_le_one i]
    have ht_sum : ∀ i, t i + (1 - t i) = 1 := fun i => by ring
    have hpoint : ∀ i : Fin n, f (x i) ≤ t i * f S + (1 - t i) * f 0 := by
      intro i
      have hconv := hf.2 hS_mem h0 (ht0 i) (ht1 i) (ht_sum i)
      have hleft : t i • S + (1 - t i) • (0 : ℝ) = x i := by
        dsimp [t]
        simp only [smul_eq_mul, mul_zero, add_zero]
        exact div_mul_cancel₀ (x i) (ne_of_gt hSpos)
      have hright : t i • f S + (1 - t i) • f 0 =
          t i * f S + (1 - t i) * f 0 := by
        simp only [smul_eq_mul]
      rw [hleft, hright] at hconv
      exact hconv
    have hsum_le : ∑ i : Fin n, p i * f (x i) ≤
        ∑ i : Fin n, p i * (t i * f S + (1 - t i) * f 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_left (hpoint i) (le_trans zero_le_one (hp i))
    have hterm : ∀ i : Fin n,
        p i * (t i * f S + (1 - t i) * f 0)
          = ((p i * x i) / S) * f S + (p i - (p i * x i) / S) * f 0 := by
      intro i
      dsimp [t]
      rw [mul_add]
      congr 1
      · rw [← mul_assoc, mul_div_assoc']
      · rw [← mul_assoc, mul_sub, mul_one, mul_div_assoc']
    have hsum_term : ∑ i : Fin n, p i * (t i * f S + (1 - t i) * f 0)
        = ∑ i : Fin n,
            (((p i * x i) / S) * f S + (p i - (p i * x i) / S) * f 0) :=
      Finset.sum_congr rfl fun i _ => hterm i
    have hsum1 : ∑ i : Fin n, ((p i * x i) / S) * f S = f S := by
      calc
        ∑ i : Fin n, ((p i * x i) / S) * f S
            = (∑ i : Fin n, (p i * x i) / S) * f S := by rw [← Finset.sum_mul]
        _ = ((∑ i : Fin n, p i * x i) / S) * f S := by rw [← Finset.sum_div]
        _ = (S / S) * f S := by rw [← hSdef]
        _ = 1 * f S := by rw [div_self (ne_of_gt hSpos)]
        _ = f S := by rw [one_mul]
    have hsum2 : ∑ i : Fin n, (p i - (p i * x i) / S) * f 0
        = ((∑ i : Fin n, p i) - 1) * f 0 := by
      calc
        ∑ i : Fin n, (p i - (p i * x i) / S) * f 0
            = (∑ i : Fin n, (p i - (p i * x i) / S)) * f 0 := by
              rw [← Finset.sum_mul]
        _ = ((∑ i : Fin n, p i) - ∑ i : Fin n, (p i * x i) / S) * f 0 := by
              rw [Finset.sum_sub_distrib]
        _ = ((∑ i : Fin n, p i) - (∑ i : Fin n, p i * x i) / S) * f 0 := by
              rw [← Finset.sum_div]
        _ = ((∑ i : Fin n, p i) - 1) * f 0 := by
              have hSS : (∑ i : Fin n, p i * x i) / S = 1 := by
                rw [← hSdef]
                exact div_self (ne_of_gt hSpos)
              rw [hSS]
    have hfinal : ∑ i : Fin n, p i * f (x i) ≤
        f S + ((∑ i : Fin n, p i) - 1) * f 0 := by
      calc
        ∑ i : Fin n, p i * f (x i)
            ≤ ∑ i : Fin n, p i * (t i * f S + (1 - t i) * f 0) := hsum_le
        _ = f S + ((∑ i : Fin n, p i) - 1) * f 0 := by
          rw [hsum_term, Finset.sum_add_distrib, hsum1, hsum2]
    exact hfinal

end Petrovic
