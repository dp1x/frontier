import FormalConjectures.ErdosProblems.«1201»

/-
# Candidate for `Erdos1201.erdos_1201` (Erdős Problem 1201)

For `ε η > 0` the problem asks for `k` such that the lower density of the `n`
with `P(n (n+1) ⋯ (n+k)) > n ^ (1 - ε)` is at least `1 - η`, where `P` is the
greatest prime divisor.

The statement is open for `0 < ε < 1/2`.  Erdős proved the case `ε = 1/2`,
and since `Erdos1201Set ε k` is monotone in `ε` (for `n ≥ 2` the threshold
`n ^ (1 - ε)` decreases as `ε` grows) that covers every `ε ≥ 1/2`.

This candidate proves the elementary range `1 ≤ ε` with `k = 0`: for `n ≥ 1`
one has `n ^ (1 - ε) ≤ 1`, while for `n ≥ 2` a prime divisor `p ≥ 2` of `n`
already gives `sSup {p | p.Prime ∧ p ∣ n} ≥ 2`.  Hence `Erdos1201Set ε 0`
contains every `n ≥ 2`, its counting function is at least `x - 2`, and the
lower density is `1`.  The range `0 < ε < 1` is left open below.
-/

open Nat Filter Finset
open scoped Classical

namespace OMA

theorem solution : type_of% @Erdos1201.erdos_1201 := by
  intro ε hε η hη
  classical
  by_cases hε1 : 1 ≤ ε
  · -- Elementary range `1 ≤ ε`: `k = 0` works.
    refine ⟨0, ?_⟩
    apply Filter.le_liminf_of_le
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * η⁻¹)
    refine Filter.eventually_atTop.mpr ⟨max 2 N, fun x hx => ?_⟩
    have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hxη : 2 * η⁻¹ ≤ (x : ℝ) := by
      have h2 : (N : ℝ) ≤ (x : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) hx : N ≤ x)
      exact le_trans (le_of_lt hN) h2
    have mem_set : ∀ n : ℕ, 2 ≤ n → n ∈ Erdos1201Set ε 0 := by
      intro n hn
      have hprod : ∏ i ∈ Finset.range (0 + 1), (n + i) = n := by simp
      unfold Erdos1201Set
      simp only [Set.mem_setOf_eq, hprod]
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hbdd : BddAbove {q : ℕ | q.Prime ∧ q ∣ n} :=
        ⟨n, fun q hq => Nat.le_of_dvd (by omega) hq.2⟩
      have hsup : 2 ≤ sSup {q : ℕ | q.Prime ∧ q ∣ n} :=
        le_trans hp.two_le (le_csSup hbdd ⟨hp, hpdvd⟩)
      have hsupR : (2 : ℝ) ≤ (sSup {q : ℕ | q.Prime ∧ q ∣ n} : ℝ) := by
        exact_mod_cast hsup
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hth : (n : ℝ) ^ (1 - ε) ≤ 1 := by
        have h1 : (n : ℝ) ^ (1 - ε) = (n : ℝ)⁻¹ ^ (ε - 1) := by
          rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
          congr 1
          ring
        rw [h1]
        exact Real.rpow_le_one (by positivity) (inv_le_one_of_one_le hn1) (by linarith)
      linarith
    have hcount : Nat.count (fun n => 2 ≤ n) x ≤ Nat.count (fun n => n ∈ Erdos1201Set ε 0) x :=
      Nat.count_mono_left (fun k _ hk => mem_set k hk)
    have hcount2 : Nat.count (fun n => 2 ≤ n) x = x - 2 := by
      rw [Nat.count_eq_card_filter_range]
      have hfilter : (Finset.range x).filter (fun n => 2 ≤ n) = ((Finset.range x).erase 0).erase 1 := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
        omega
      have h0 : 0 ∈ Finset.range x := by
        simp only [Finset.mem_range]
        omega
      have h1 : 1 ∈ (Finset.range x).erase 0 := by
        rw [Finset.mem_erase]
        exact ⟨by norm_num, by simp only [Finset.mem_range]; omega⟩
      rw [hfilter, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h0, Finset.card_range]
      omega
    have hcount' : x - 2 ≤ Nat.count (fun n => n ∈ Erdos1201Set ε 0) x := by
      rw [← hcount2]
      exact hcount
    have hcast : ((x - 2 : ℕ) : ℝ) = (x : ℝ) - 2 := by
      rw [Nat.cast_sub hx2]
      norm_num
    have hcR : (x : ℝ) - 2 ≤ (Nat.count (fun n => n ∈ Erdos1201Set ε 0) x : ℝ) := by
      rw [← hcast]
      exact_mod_cast hcount'
    have hdiv : ((x : ℝ) - 2) / (x : ℝ) ≤
        (Nat.count (fun n => n ∈ Erdos1201Set ε 0) x : ℝ) / (x : ℝ) :=
      div_le_div_of_nonneg_right hcR (le_of_lt hxpos)
    have hmul : 2 ≤ (x : ℝ) * η := by
      have h := mul_le_mul_of_nonneg_right hxη (le_of_lt hη)
      have h2 : (2 * η⁻¹) * η = 2 := by
        rw [mul_assoc, inv_mul_cancel₀ hη.ne', mul_one]
      rwa [h2] at h
    have h2x : 2 / (x : ℝ) ≤ η := by
      rw [div_le_iff₀ hxpos]
      linarith [hmul, mul_comm (x : ℝ) η]
    have hsplit : ((x : ℝ) - 2) / (x : ℝ) = 1 - 2 / (x : ℝ) := by
      rw [sub_div, div_self hxpos.ne']
    rw [hsplit] at hdiv
    have hratio : (1 : ℝ) - η ≤
        (Nat.count (fun n => n ∈ Erdos1201Set ε 0) x : ℝ) / (x : ℝ) := by
      linarith
    have hcoe : (1 - η : EReal) = ((1 - η : ℝ) : EReal) := by
      rw [EReal.coe_sub, EReal.coe_one]
    calc (1 - η : EReal) = ((1 - η : ℝ) : EReal) := hcoe
      _ ≤ (((Nat.count (fun n => n ∈ Erdos1201Set ε 0) x : ℝ) / (x : ℝ)) : EReal) :=
          EReal.coe_le_coe hratio
  · -- `0 < ε < 1`.
    -- For `1/2 ≤ ε` this would follow from the known `ε = 1/2` case
    -- (`Erdos1201.erdos_1201.variants.epsilon_half`, which is itself unproved in
    -- the imported file, so it is not reused here) by monotonicity of
    -- `Erdos1201Set` in `ε`.  For `0 < ε < 1/2` the statement is the open case
    -- of Erdős Problem 1201 and no proof is known.
    exact ?_

end OMA
