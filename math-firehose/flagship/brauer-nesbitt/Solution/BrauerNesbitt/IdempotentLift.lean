import Mathlib

open Polynomial Finset

namespace BrauerNesbitt

variable {A : Type*} [Ring A]

/-- Characteristic-free idempotent lifting modulo a nilpotent two-sided ideal.

Given a two-sided ideal `J` with `J ^ N = ⊥` and `x * x - x ∈ J`, the element
`e = u(x)` where `u = ∑ j ∈ Ico N (2N), X^j (1-X)^(2N-1-j) * ↑(choose (2N-1) j)`
in `Polynomial ℤ` satisfies `e * e = e` and `e ≡ x (mod J)`. No division by
anything is used, so this is valid in every characteristic, including `2`. -/
theorem idempotentLift_mod_pow_eq_bot {J : Ideal A} [J.IsTwoSided] {N : ℕ} (hN : 1 ≤ N)
    (hJN : J ^ N = ⊥) {x : A} (hx : x * x - x ∈ J) :
    ∃ e : A, e * e = e ∧ Ideal.Quotient.mk J e = Ideal.Quotient.mk J x := by
  classical
  set m := 2 * N - 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hm2 : m + 1 = 2 * N := by omega
  let f : ℕ → Polynomial ℤ := fun j => X ^ j * (1 - X) ^ (m - j) * (m.choose j : Polynomial ℤ)
  have hf : ∀ j, f j = X ^ j * (1 - X) ^ (m - j) * (m.choose j : Polynomial ℤ) := fun _ => rfl
  let u : Polynomial ℤ := ∑ j ∈ Finset.Ico N (2 * N), f j
  let v : Polynomial ℤ := ∑ j ∈ Finset.range N, f j
  have hu_def : u = ∑ j ∈ Finset.Ico N (2 * N), f j := rfl
  have hv_def : v = ∑ j ∈ Finset.range N, f j := rfl
  have huv : u + v = 1 := by
    have hsum : (∑ j ∈ Finset.range (m + 1), f j) = 1 := by
      rw [← add_pow X (1 - X) m]
      simp
    have hsplit := Finset.sum_range_add_sum_Ico f (show N ≤ 2 * N by omega)
    rw [← hm2] at hsplit
    rw [hu_def, hv_def, add_comm, ← hsum]
    exact hsplit
  have hu_dvd : (X : Polynomial ℤ) ^ N ∣ u := by
    rw [hu_def]
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = N + k := ⟨j - N, by omega⟩
    refine ⟨X ^ k * (1 - X) ^ (m - (N + k)) * ((m.choose (N + k) : ℕ) : Polynomial ℤ), ?_⟩
    rw [hf, pow_add]
    ring
  have hv_dvd : (1 - X : Polynomial ℤ) ^ N ∣ v := by
    rw [hv_def]
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨k, hk⟩ : ∃ k, m - j = N + k := ⟨m - j - N, by omega⟩
    refine ⟨X ^ j * (1 - X) ^ k * ((m.choose j : ℕ) : Polynomial ℤ), ?_⟩
    rw [hf, hk, pow_add]
    ring
  obtain ⟨u', hu'⟩ := hu_dvd
  obtain ⟨v', hv'⟩ := hv_dvd
  have huv_mul : u * v = (X * (1 - X)) ^ N * (u' * v') := by
    rw [hu', hv', mul_pow]
    ring
  let evalX : Polynomial ℤ →+* A := (Polynomial.aeval (R := ℤ) x).toRingHom
  set e : A := evalX u with he_def
  have hev : evalX v = 1 - e := by
    have h := congrArg evalX huv
    simp only [map_add, map_one] at h
    rw [← he_def] at h
    rw [← h]
    abel
  have hy : x * (1 - x) ∈ J := by
    have h := J.neg_mem hx
    convert h using 1
    noncomm_ring
  have key : e * (1 - e) = 0 := by
    have h := congrArg evalX huv_mul
    have hX : evalX X = x := by simp [evalX]
    simp only [map_mul, map_pow, map_sub, map_one, hX] at h
    rw [← he_def, hev] at h
    have hmem : (x * (1 - x)) ^ N * (evalX u' * evalX v') ∈ J ^ N :=
      (J ^ N).mul_mem_right _ (Ideal.pow_mem_pow hy N)
    rw [hJN, Submodule.mem_bot] at hmem
    rw [h, hmem]
  have hee : e * e = e := by
    have h := key
    rw [mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  refine ⟨e, hee, ?_⟩
  set q : A →+* A ⧸ J := Ideal.Quotient.mk J
  have hqx : q x * q x = q x := by
    have h0 : q (x * x - x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [map_sub, map_mul, sub_eq_zero] at h0
    exact h0
  have hpow : ∀ k, (q x) ^ (k + 1) = q x := by
    intro k
    induction k with
    | zero => rw [pow_one]
    | succ k ih => rw [pow_succ, ih, hqx]
  have h1x : (1 - q x) * (1 - q x) = 1 - q x := by
    have h : (1 - q x) * (1 - q x) = 1 - q x - q x + q x * q x := by noncomm_ring
    rw [h, hqx]
    abel
  have hpow1 : ∀ k, (1 - q x) ^ (k + 1) = 1 - q x := by
    intro k
    induction k with
    | zero => rw [pow_one]
    | succ k ih => rw [pow_succ, ih, h1x]
  have hmk0 : q x * (1 - q x) = 0 := by
    rw [mul_sub, mul_one, hqx, sub_self]
  let evalQX : Polynomial ℤ →+* A ⧸ J := (Polynomial.aeval (R := ℤ) (q x)).toRingHom
  have hqcomp : q.comp evalX = evalQX := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [evalX, evalQX]
    · simp [evalX, evalQX]
  have haeval : ∀ p : Polynomial ℤ, q (evalX p) = evalQX p :=
    fun p => DFunLike.congr_fun hqcomp p
  have hqe : q e = q x := by
    rw [he_def, haeval, hu_def, map_sum, ← hm2,
      Finset.sum_Ico_succ_top (show N ≤ m by omega)]
    have hqX : evalQX X = q x := by simp [evalQX]
    have hzero : (∑ j ∈ Finset.Ico N m, evalQX (f j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hexp : evalQX (f j)
          = (q x) ^ j * (1 - q x) ^ (m - j) * evalQX (m.choose j : Polynomial ℤ) := by
        rw [hf]
        simp only [map_mul, map_pow, map_sub, map_one, hqX]
      rw [hexp]
      obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, m - (a + 1) = b + 1 := ⟨m - (a + 1) - 1, by omega⟩
      rw [hb, hpow a, hpow1 b, hmk0]
      simp
    rw [hzero, zero_add, hf]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
    rw [map_pow, hqX, show m = (m - 1) + 1 by omega, hpow]
  exact hqe

end BrauerNesbitt
