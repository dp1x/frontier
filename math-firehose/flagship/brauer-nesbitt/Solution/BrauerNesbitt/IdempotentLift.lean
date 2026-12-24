import Mathlib

open Polynomial Finset

namespace BrauerNesbitt

variable {A : Type*} [Ring A]

/-- Characteristic-free idempotent lifting modulo a nilpotent two-sided ideal.

Given a two-sided ideal `J` with `J ^ N = ⊥` and `x * x - x ∈ J`, the element
`e = u(x)` where `u = ∑ j ∈ Ico N (2N), ↑(choose (2N-1) j) X^j (1-X)^(2N-1-j)`
in `Polynomial ℤ` satisfies `e * e = e` and `e ≡ x (mod J)`. No division by
anything is used, so this is valid in every characteristic, including `2`. -/
theorem idempotentLift_mod_pow_eq_bot {J : Ideal A} [J.IsTwoSided] {N : ℕ} (hN : 1 ≤ N)
    (hJN : J ^ N = ⊥) {x : A} (hx : x * x - x ∈ J) :
    ∃ e : A, e * e = e ∧ Ideal.Quotient.mk J e = Ideal.Quotient.mk J x := by
  classical
  set m := 2 * N - 1 with hm
  have hm1 : 1 ≤ m := by omega
  have hm2 : m + 1 = 2 * N := by omega
  -- The binomial terms for `(X + (1 - X)) ^ m`, in the exact form of `add_pow`.
  let f : ℕ → Polynomial ℤ := fun j => X ^ j * (1 - X) ^ (m - j) * (m.choose j : Polynomial ℤ)
  have hf : ∀ j, f j = X ^ j * (1 - X) ^ (m - j) * (m.choose j : Polynomial ℤ) := fun j => rfl
  let u : Polynomial ℤ := ∑ j ∈ Finset.Ico N (2 * N), f j
  let v : Polynomial ℤ := ∑ j ∈ Finset.range N, f j
  have hu_def : u = ∑ j ∈ Finset.Ico N (2 * N), f j := rfl
  have hv_def : v = ∑ j ∈ Finset.range N, f j := rfl
  have huv : u + v = 1 := by
    have hsum : (∑ j ∈ Finset.range (m + 1), f j) = 1 := by
      rw [← add_pow X (1 - X) m]
      simp
    have hsplit := Finset.sum_range_add_sum_Ico f (show N ≤ 2 * N by omega)
    rw [hu_def, hv_def, add_comm, ← hm2, ← hsum]
    rw [← hm2] at hsplit
    exact hsplit.symm
  -- `X ^ N ∣ u`
  have hu_dvd : (X : Polynomial ℤ) ^ N ∣ u := by
    rw [hu_def]
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = N + k := ⟨j - N, by omega⟩
    refine ⟨X ^ k * (1 - X) ^ (m - (N + k)) * ((m.choose (N + k) : ℕ) : Polynomial ℤ), ?_⟩
    rw [hf, pow_add]
    ring
  -- `(1 - X) ^ N ∣ v`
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
  -- Push forward along `aeval x`.
  set e : A := Polynomial.aeval x u with he_def
  have hev : Polynomial.aeval x v = 1 - e := by
    have h := congrArg (fun p : Polynomial ℤ => Polynomial.aeval x p) huv
    simp only [map_add, map_one] at h
    rw [← he_def] at h
    rw [← h]
    abel
  have hy : x * (1 - x) ∈ J := by
    have h := J.neg_mem hx
    convert h using 1
    noncomm_ring
  have key : e * (1 - e) = 0 := by
    have h := congrArg (fun p : Polynomial ℤ => Polynomial.aeval x p) huv_mul
    simp only [map_mul, map_pow, Polynomial.aeval_X, map_sub, Polynomial.aeval_one] at h
    rw [← he_def, hev] at h
    have hmem : (x * (1 - x)) ^ N * Polynomial.aeval x (u' * v')
        ∈ J ^ N := (J ^ N).mul_mem_right _ (Ideal.pow_mem_pow hy N)
    rw [hJN, Submodule.mem_bot] at hmem
    rw [hmem] at h
    exact h
  have hee : e * e = e := by
    have h := key
    rw [mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  refine ⟨e, hee, ?_⟩
  -- Congruence modulo `J`: `q e = q x` where `q = Ideal.Quotient.mk J`.
  set q : A →+* A ⧸ J := Ideal.Quotient.mk J with hq_def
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
  have haeval : ∀ p : Polynomial ℤ, q (Polynomial.aeval x p) = Polynomial.aeval (q x) p := by
    intro p
    have hC : ∀ a : ℤ, (q.comp (Polynomial.aeval x)) (C a)
        = (Polynomial.aeval (q x)) (C a) := by
      intro a
      simp
    have hX : (q.comp (Polynomial.aeval x)) X = (Polynomial.aeval (q x)) X := by simp
    exact DFunLike.congr_fun (Polynomial.ringHom_ext hC hX) p
  have hqe : q e = q x := by
    rw [he_def, haeval, hu_def, map_sum]
    have htop : 2 * N = m + 1 := hm2.symm
    rw [htop, Finset.sum_Ico_succ_top (show N ≤ m by omega)]
    have hzero : (∑ j ∈ Finset.Ico N m, Polynomial.aeval (q x) (f j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hexp : Polynomial.aeval (q x) (f j)
          = (q x) ^ j * (1 - q x) ^ (m - j) * ((m.choose j : ℕ) : A ⧸ J) := by
        rw [hf]
        simp [map_mul, map_pow, map_sub]
      rw [hexp]
      obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, m - (a + 1) = b + 1 := ⟨m - (a + 1) - 1, by omega⟩
      rw [hb, hpow a, hpow1 b, hmk0, zero_mul, zero_mul]
    rw [hzero, zero_add, hf]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
    rw [map_mul, map_pow, Polynomial.aeval_X, show m = (m - 1) + 1 by omega, hpow]
  exact hqe

end BrauerNesbitt
