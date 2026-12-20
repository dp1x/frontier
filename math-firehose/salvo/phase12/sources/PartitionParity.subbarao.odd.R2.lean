-- Credit: @MBimrose
import FormalConjectures.Paper.PartitionParity
import Mathlib

/-! Radu's corollary that every arithmetic progression contains infinitely many odd partition
values, derived from his existence theorem on canonical moduli.  The existence theorem is split
into the 6-smooth case (Hirschhorn-Subbarao / Boylan-Ono) and the case with a 6-rough factor
`u > 1` (Ono-Radu).  Once one odd term in every progression is available, Corollary 1.4 follows
by the elementary cutoff/scaling argument formalized below: if all terms at or beyond `n₀` in
`A₀ n + B₀` were even, apply existence to `A₁ = 2 A₀ n₀`, `B₁ = A₀ n₀ + B₀`.
This formalizes Radu, J. Reine Angew. Math. 672 (2012), 161-175,
https://doi.org/10.1515/crelle.2011.165. -/

namespace OMA.R_PartitionParity_subbarao_odd_R2

open scoped Classical BigOperators

/- The 6-smooth case of Radu's existence theorem (Hirschhorn-Subbarao / Boylan-Ono). -/
def H1 : Prop :=
  ∀ (A B r₀ : ℕ), 3 ≤ A → 1 ≤ B → r₀ < 2 ^ A * 3 ^ B →
    ∃ n : ℕ, n ≡ r₀ [MOD 2 ^ A * 3 ^ B] ∧ Odd (Nat.partitionNumber n)

/-- Radu's existence theorem on canonical moduli with a 6-rough factor `u > 1`. -/
def H2 : Prop :=
  ∀ (A B u r₀ : ℕ), 3 ≤ A → 1 ≤ B → 1 < u → u.Coprime 6 →
    let M := 2 ^ A * 3 ^ B * u
    r₀ < M → ∃ n : ℕ, n ≡ r₀ [MOD M] ∧ Odd (Nat.partitionNumber n)

private lemma factor_two_three_coprime6 :
    ∀ t : ℕ, 0 < t → ∃ a b u : ℕ, t = 2 ^ a * 3 ^ b * u ∧ u.Coprime 6 := by
  -- Two applications of Mathlib's prime-power/coprime-remainder factorization.  This is
  -- deliberately a direct library extraction, not a port of the earlier inductive reduction.
  intro t ht
  obtain ⟨a, v, h2v, rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (n := t) (Nat.ne_of_gt ht) 2 (by decide)
  have hv : v ≠ 0 := by
    intro hv
    simp [hv] at ht
  obtain ⟨b, u, h3u, rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (n := v) hv 3 (by decide)
  have h2u : ¬ 2 ∣ u := by
    intro h2u
    apply h2v
    simpa [Nat.mul_comm] using dvd_mul_of_dvd_right h2u (3 ^ b)
  refine ⟨a, b, u, by ring, ?_⟩
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.coprime_mul_iff_right]
  exact ⟨(Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2u |>.symm,
         (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3u |>.symm⟩

/-- Radu, Corollary 1.4, specialized to odd values. -/
theorem main : H1 → H2 → type_of% @PartitionParity.subbarao.odd := by
  intro hsmooth hrough
  have hex : ∀ r t : ℕ, 0 < t →
      ∃ n : ℕ, n ≡ r [MOD t] ∧ Odd (Nat.partitionNumber n) := by
    intro r t ht
    obtain ⟨a, b, u, ht_eq, hu_cop⟩ := factor_two_three_coprime6 t ht
    have hu_pos : 0 < u := by
      by_contra hu0
      have hz : u = 0 := by omega
      rw [hz, mul_zero] at ht_eq
      omega
    let A : ℕ := max a 3
    let B : ℕ := max b 1
    have hA3 : 3 ≤ A := le_max_right a 3
    have hB1 : 1 ≤ B := le_max_right b 1
    let M : ℕ := 2 ^ A * 3 ^ B * u
    have hM_pos : 0 < M := by
      have : 0 < 2 ^ A * 3 ^ B := by positivity
      exact Nat.mul_pos this hu_pos
    have ht_dvd_M : t ∣ M := by
      rw [ht_eq]
      have h2 : 2 ^ a ∣ 2 ^ A := Nat.pow_dvd_pow 2 (le_max_left a 3)
      have h3 : 3 ^ b ∣ 3 ^ B := Nat.pow_dvd_pow 3 (le_max_left b 1)
      exact mul_dvd_mul (mul_dvd_mul h2 h3) dvd_rfl
    let r₀ : ℕ := r % M
    have hr₀_lt : r₀ < M := Nat.mod_lt r hM_pos
    have hr₀_mod_t : r₀ ≡ r [MOD t] := (Nat.mod_modEq r M).of_dvd ht_dvd_M
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hu_pos) with hu1 | hu_gt1
    · have hM_smooth : M = 2 ^ A * 3 ^ B := by
        dsimp [M]
        rw [← hu1]
        simp
      have hr₀_lt' : r₀ < 2 ^ A * 3 ^ B := by rwa [← hM_smooth]
      obtain ⟨n, hn_mod, hn_odd⟩ := hsmooth A B r₀ hA3 hB1 hr₀_lt'
      rw [← hM_smooth] at hn_mod
      exact ⟨n, (hn_mod.of_dvd ht_dvd_M).trans hr₀_mod_t, hn_odd⟩
    · obtain ⟨n, hn_mod, hn_odd⟩ := hrough A B u r₀ hA3 hB1 hu_gt1 hu_cop hr₀_lt
      exact ⟨n, (hn_mod.of_dvd ht_dvd_M).trans hr₀_mod_t, hn_odd⟩
  intro r t ht
  apply Set.infinite_of_forall_exists_gt
  intro N
  let B₀ : ℕ := r % t
  let n₀ : ℕ := N + 1
  let A₁ : ℕ := 2 * t * n₀
  let B₁ : ℕ := t * n₀ + B₀
  have hB₀ : B₀ < t := Nat.mod_lt _ ht
  have hn₀ : 0 < n₀ := Nat.succ_pos _
  have hA₁ : 0 < A₁ := by
    dsimp [A₁]
    positivity
  have hB₁A₁ : B₁ < A₁ := by
    dsimp [A₁, B₁]
    nlinarith
  obtain ⟨n, hnmod, hnodd⟩ := hex B₁ A₁ hA₁
  have ht_dvd_A₁ : t ∣ A₁ := by
    refine ⟨2 * n₀, ?_⟩
    dsimp [A₁]
    ring
  have hnmodt : n ≡ B₁ [MOD t] := hnmod.of_dvd ht_dvd_A₁
  have hB₁mod : B₁ ≡ r [MOD t] := by
    rw [Nat.ModEq]
    simp [B₁, B₀, Nat.add_mod]
  have hnmodr : n ≡ r [MOD t] := hnmodt.trans hB₁mod
  have hmod_eq : n % A₁ = B₁ := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hB₁A₁] at hnmod
    exact hnmod
  have hB₁n : B₁ ≤ n := by
    calc
      B₁ = n % A₁ := hmod_eq.symm
      _ ≤ n := Nat.mod_le _ _
  have hn₀_le : n₀ ≤ t * n₀ := by
    calc
      n₀ = 1 * n₀ := (one_mul _).symm
      _ ≤ t * n₀ := Nat.mul_le_mul_right n₀ ht
  have hle : t * n₀ ≤ B₁ := by
    simp [B₁]
  have hn₀_le' : N + 1 ≤ t * n₀ := by
    simpa [n₀] using hn₀_le
  have hNn : N < n := by
    omega
  exact ⟨n, ⟨hnmodr, hnodd⟩, hNn⟩

end OMA.R_PartitionParity_subbarao_odd_R2
