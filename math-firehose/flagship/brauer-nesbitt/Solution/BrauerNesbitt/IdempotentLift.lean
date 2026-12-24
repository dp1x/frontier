import Mathlib

/-!
# Characteristic-free idempotent lifting

Given any ring `A`, `N > 0`, and `x : A` with `(x * x - x) ^ N = 0`,
there exists an idempotent `e : A` (`e * e = e`) that maps to `q x` under
every ring homomorphism `q : A →+* Q` killing `x * x - x`.
Works in every characteristic (including char = 2).
-/

namespace BrauerNesbitt

open Polynomial

private lemma pow_eq_self_of_idem {R : Type*} [Ring R] {y : R} (hy : y * y = y) :
    ∀ m : ℕ, 0 < m → y ^ m = y
  | 0, hm => absurd hm (lt_irrefl 0)
  | 1, _ => pow_one y
  | m + 2, _ => by
    rw [pow_succ, pow_eq_self_of_idem hy (m + 1) (Nat.succ_pos m), hy]

private lemma aeval_eq_of_ringHom {A Q : Type*} [Ring A] [Ring Q]
    (q : A →+* Q) (x : A) (p : Polynomial ℤ) :
    q (Polynomial.aeval x p) = Polynomial.aeval (q x) p := by
  change q (p.eval₂ (Int.castRingHom A) x) = p.eval₂ (Int.castRingHom Q) (q x)
  rw [Polynomial.hom_eval₂]
  have hcomp : q.comp (Int.castRingHom A) = Int.castRingHom Q := RingHom.ext_int _ _
  rw [hcomp]

lemma lift_idempotent {A : Type*} [Ring A] {N : ℕ} (hN : 0 < N)
    (x : A) (hx : (x * x - x) ^ N = 0) :
    ∃ e : A, e * e = e ∧
      ∀ {Q : Type*} [Ring Q] (q : A →+* Q), q (x * x - x) = 0 → q e = q x := by
  let term : ℕ → Polynomial ℤ := fun j =>
    C ((2 * N - 1).choose j : ℤ) * X ^ j * (1 - X) ^ (2 * N - 1 - j)
  let u : Polynomial ℤ := ∑ j ∈ Finset.Ico N (2 * N), term j
  let v : Polynomial ℤ := ∑ j ∈ Finset.range N, term j
  have hsum : v + u = 1 := by
    dsimp only [v, u, term]
    rw [Finset.sum_range_add_sum_Ico _ (by omega : N ≤ 2 * N)]
    have h2N : 2 * N = (2 * N - 1) + 1 := by omega
    rw [h2N]
    have hpow := add_pow (X : Polynomial ℤ) (1 - X) (2 * N - 1)
    have h1 : (X : Polynomial ℤ) + (1 - X) = 1 := by ring
    rw [h1, one_pow] at hpow
    simpa [C_eq_natCast, mul_assoc, mul_left_comm, mul_comm] using hpow.symm
  have hv_eq : v = 1 - u := eq_sub_of_add_eq hsum
  have hdu : X ^ N ∣ u := by
    refine Finset.dvd_sum fun j hj => ?_
    have hle : N ≤ j := (Finset.mem_Ico.mp hj).1
    dsimp only [term]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X hle) _) _
  have hdv : (1 - X) ^ N ∣ v := by
    refine Finset.dvd_sum fun j hj => ?_
    have hlt : j < N := Finset.mem_range.mp hj
    dsimp only [term]
    exact dvd_mul_of_dvd_right (pow_dvd_pow (1 - X) (by omega)) _
  have hprod_dvd : (X * (1 - X)) ^ N ∣ u * (1 - u) := by
    rw [← hv_eq, mul_pow]
    exact mul_dvd_mul hdu hdv
  rcases hprod_dvd with ⟨p, hp⟩
  refine ⟨Polynomial.aeval x u, ?_, ?_⟩
  · have hmul : Polynomial.aeval x u * (1 - Polynomial.aeval x u) = 0 := by
      have heq : Polynomial.aeval x u * (1 - Polynomial.aeval x u) =
          Polynomial.aeval x (u * (1 - u)) := by
        simp [map_mul, map_sub, map_one]
      rw [heq, hp, map_mul, map_pow, map_mul, map_sub, map_one, Polynomial.aeval_X]
      have hxx : x * (1 - x) = -(x * x - x) := by noncomm_ring
      rw [hxx, neg_pow, hx, mul_zero, zero_mul]
    have hsub : Polynomial.aeval x u - Polynomial.aeval x u * Polynomial.aeval x u = 0 := by
      simpa [mul_sub, mul_one] using hmul
    exact (sub_eq_zero.mp hsub).symm
  · intro Q _ q hq
    rw [aeval_eq_of_ringHom q x u]
    set y : Q := q x
    have hy : y * y = y := by
      have hq' : y * y - y = 0 := by
        simpa [y, map_sub, map_mul] using hq
      exact sub_eq_zero.mp hq'
    have hy1 : y * (1 - y) = 0 := by rw [mul_sub, mul_one, hy, sub_self]
    have hy_comp : (1 - y) * (1 - y) = 1 - y := by
      calc
        (1 - y) * (1 - y) = 1 - y - y + y * y := by noncomm_ring
        _ = 1 - y := by rw [hy]; abel
    have htop : 2 * N = (2 * N - 1) + 1 := by omega
    dsimp only [u]
    rw [map_sum, htop, Finset.sum_Ico_succ_top (by omega : N ≤ 2 * N - 1)]
    have hzero : ∑ j ∈ Finset.Ico N (2 * N - 1), Polynomial.aeval y (term j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 0 < j := by have := (Finset.mem_Ico.mp hj).1; omega
      have hj2 : 0 < 2 * N - 1 - j := by have := (Finset.mem_Ico.mp hj).2; omega
      dsimp only [term]
      simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X,
        pow_eq_self_of_idem hy j hj1,
        pow_eq_self_of_idem hy_comp (2 * N - 1 - j) hj2]
      rw [mul_assoc, hy1, mul_zero]
    rw [hzero, zero_add]
    dsimp only [term]
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
      Nat.cast_one, map_one, one_mul, map_pow, Polynomial.aeval_X]
    exact pow_eq_self_of_idem hy (2 * N - 1) (by omega)

end BrauerNesbitt
