import Solution.Petrovic.Helpers

open scoped BigOperators

namespace Petrovic

theorem petrovic_strict_part {s : Set ℝ} {f : ℝ → ℝ} :
    StrictConvexOn ℝ s f → (0 : ℝ) ∈ s →
      ∀ {n : ℕ} (x : Fin n → ℝ),
        (∀ i, 0 ≤ x i) → (∑ i : Fin n, x i) ∈ s → 0 < ∑ i : Fin n, x i →
        (∑ i : Fin n, f (x i) = f (∑ i : Fin n, x i) + ((n : ℝ) - 1) * f 0 ↔
          ∀ i j : Fin n, x i ≠ 0 → x j ≠ 0 → i = j) := by
  intro hf h0 n x hx hS hSpos
  classical
  let S : ℝ := ∑ i : Fin n, x i
  have hSdef : S = ∑ i : Fin n, x i := rfl
  change (∑ i : Fin n, f (x i) = f S + ((n : ℝ) - 1) * f 0 ↔
    ∀ i j : Fin n, x i ≠ 0 → x j ≠ 0 → i = j)
  have hSpos' : 0 < S := hSpos
  have hS_mem : S ∈ s := by rwa [hSdef]
  have hx_le_S : ∀ i : Fin n, x i ≤ S := by
    intro i
    rw [hSdef]
    exact Finset.single_le_sum (f := x) (fun j _ => hx j) (Finset.mem_univ i)
  let t : Fin n → ℝ := fun i => x i / S
  have ht0 : ∀ i, 0 ≤ t i := fun i => div_nonneg (hx i) hSpos.le
  have ht_le_one : ∀ i, t i ≤ 1 := fun i => by
    dsimp [t]
    exact (div_le_one hSpos).mpr (hx_le_S i)
  have ht1 : ∀ i, 0 ≤ 1 - t i := fun i => by linarith [ht_le_one i]
  have ht_sum : ∀ i, t i + (1 - t i) = 1 := fun i => by ring
  let g : Fin n → ℝ := fun i => t i * f S + (1 - t i) * f 0
  have hconv : ConvexOn ℝ s f := hf.convexOn
  have hleft : ∀ i : Fin n, t i • S + (1 - t i) • (0 : ℝ) = x i := by
    intro i
    dsimp [t]
    simp only [smul_eq_mul, mul_zero, add_zero]
    exact div_mul_cancel₀ (x i) (ne_of_gt hSpos)
  have hright : ∀ i : Fin n, t i • f S + (1 - t i) • f 0 = g i := by
    intro i
    dsimp [g]
    simp only [smul_eq_mul]
  have hpoint_le : ∀ i, f (x i) ≤ g i := by
    intro i
    have h := hconv.2 hS_mem h0 (ht0 i) (ht1 i) (ht_sum i)
    rw [hleft i, hright i] at h
    exact h
  have hstrict : ∀ i, 0 < t i → 0 < 1 - t i → f (x i) < g i := by
    intro i hti h1ti
    have hne : S ≠ (0 : ℝ) := ne_of_gt hSpos
    have h := hf.2 hS_mem h0 hne hti h1ti (ht_sum i)
    rw [hleft i, hright i] at h
    exact h
  have hpoint_eq_iff : ∀ i : Fin n, f (x i) = g i ↔ x i = 0 ∨ x i = S := by
    intro i
    constructor
    · intro heq
      by_contra hnot
      have hxi_ne : x i ≠ 0 := fun hxi0 => hnot (Or.inl hxi0)
      have hxi_neS : x i ≠ S := fun hxiS => hnot (Or.inr hxiS)
      have hti_pos : 0 < t i := by
        dsimp [t]
        exact div_pos (lt_of_le_of_ne (hx i) (Ne.symm hxi_ne)) hSpos
      have hti_ne_one : t i ≠ 1 := by
        intro hti1
        dsimp [t] at hti1
        exact hxi_neS ((div_eq_one_iff_eq (ne_of_gt hSpos)).mp hti1)
      have h1ti_pos : 0 < 1 - t i := by
        have hlt : t i < 1 := lt_of_le_of_ne (ht_le_one i) hti_ne_one
        linarith
      have hlt := hstrict i hti_pos h1ti_pos
      linarith
    · intro hxzero_or_S
      rcases hxzero_or_S with hxi0 | hxiS
      · have hti0 : t i = 0 := by dsimp [t]; rw [hxi0, zero_div]
        dsimp [g]
        rw [hxi0, hti0]
        ring
      · have hti1 : t i = 1 := by
          dsimp [t]
          rw [hxiS, div_self (ne_of_gt hSpos)]
        dsimp [g]
        rw [hxiS, hti1]
        ring
  have hsum_t : ∑ i : Fin n, t i = 1 := by
    dsimp [t]
    rw [← Finset.sum_div, ← hSdef, div_self (ne_of_gt hSpos)]
  have hsum_1t : ∑ i : Fin n, (1 - t i) = (n : ℝ) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum_t]
  have hsum_g : ∑ i : Fin n, g i = f S + ((n : ℝ) - 1) * f 0 := by
    dsimp [g]
    rw [Finset.sum_add_distrib]
    simp_rw [← Finset.sum_mul]
    rw [hsum_t, hsum_1t, one_mul]
  have hpoint_all : (∀ i : Fin n, f (x i) = g i) ↔
      ∀ i : Fin n, x i = 0 ∨ x i = S := by
    constructor
    · intro h i
      exact (hpoint_eq_iff i).mp (h i)
    · intro h i
      exact (hpoint_eq_iff i).mpr (h i)
  have heq_iff : (∑ i : Fin n, f (x i) = f S + ((n : ℝ) - 1) * f 0) ↔
      ∀ i : Fin n, x i = 0 ∨ x i = S := by
    rw [← hsum_g]
    have h2 : (∑ i : Fin n, f (x i) = ∑ i : Fin n, g i) ↔
        ∑ i : Fin n, (g i - f (x i)) = 0 := by
      rw [Finset.sum_sub_distrib]
      constructor <;> intro h <;> linarith
    have h3 : (∑ i : Fin n, (g i - f (x i)) = 0) ↔
        ∀ i : Fin n, f (x i) = g i := by
      constructor
      · intro hzero i
        have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ g j - f (x j) :=
          fun j _ => sub_nonneg.mpr (hpoint_le j)
        have h := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hzero i (Finset.mem_univ i)
        exact (sub_eq_zero.mp h).symm
      · intro hall
        apply Finset.sum_eq_zero
        intro i _
        exact sub_eq_zero.mpr (hall i).symm
    exact h2.trans (h3.trans hpoint_all)
  have hzero_iff_pair : (∀ i : Fin n, x i = 0 ∨ x i = S) ↔
      ∀ i j : Fin n, x i ≠ 0 → x j ≠ 0 → i = j := by
    constructor
    · intro hzero i j hi hj
      have hxiS : x i = S := (hzero i).resolve_left hi
      have hxjS : x j = S := (hzero j).resolve_left hj
      by_contra hij
      have hsum_erase : x i + ∑ k ∈ (Finset.univ : Finset (Fin n)).erase i, x k = S := by
        rw [hSdef]
        exact Finset.add_sum_erase (Finset.univ : Finset (Fin n)) x (Finset.mem_univ i)
      have hj_erase : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      have hxj_le : x j ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)).erase i, x k :=
        Finset.single_le_sum (f := x) (fun k _ => hx k) hj_erase
      linarith [hsum_erase, hxj_le, hxiS, hxjS, hSpos]
    · intro hpair i
      have hex : ∃ i : Fin n, x i ≠ 0 := by
        by_contra hnone
        have hall0 : ∀ i : Fin n, x i = 0 := by
          intro i
          by_contra hi
          exact hnone ⟨i, hi⟩
        have hS0 : S = 0 := by
          rw [hSdef]
          exact Finset.sum_eq_zero fun i _ => hall0 i
        linarith
      obtain ⟨i0, hi0⟩ := hex
      by_cases hxi : x i = 0
      · exact Or.inl hxi
      · right
        have hii0 : i = i0 := hpair i i0 hxi hi0
        have hsum_single : ∑ k : Fin n, x k = x i0 :=
          Finset.sum_eq_single i0
            (fun k _ hk => by
              by_contra hk0
              exact hk (hpair k i0 hk0 hi0))
            (fun hnot => absurd (Finset.mem_univ i0) hnot)
        have hS_eq : S = x i0 := by
          rw [hSdef]
          exact hsum_single
        rw [hii0]
        exact hS_eq.symm
  exact heq_iff.trans hzero_iff_pair

end Petrovic
