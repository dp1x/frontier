/-
Partial progress on OeisA119563.conjecture, for

  a n = 2 ^ (2 ^ n) + 2 ^ n - 1

and the open question whether infinitely many a n are prime.

The full conjecture is an open research problem.  What is proved here is
the structure that is actually available:

* a n is positive;
* 2 ^ n <= 2 ^ (2 ^ n), the exponent comparison used for truncation-free
  arithmetic;
* the exact identity

      a (n + 1) = a n * (2 ^ (2 ^ n) - 2 ^ n + 1) + (2 ^ n) ^ 2;

* a (n + 1) is odd;
* consecutive terms are coprime: (a n).gcd (a (n + 1)) = 1, hence
  Nat.Coprime (a n) (a (n + 1));
* 0 lies in the set of indices at which a n is prime.

The identity is first proved over the integers (a_succ_eq_int), where the
truncated subtraction of Nat disappears, and then transported back to Nat
with Nat.cast_injective.
-/

import FormalConjectures.OEIS.«119563»
import Mathlib.Tactic

namespace OeisA119563

lemma a_pos (n : ℕ) : 0 < a n := by
  unfold a
  have hx : 0 < 2 ^ (2 ^ n) := pow_pos (by norm_num) _
  have ht : 0 < 2 ^ n := pow_pos (by norm_num) n
  omega

lemma cast_a (n : ℕ) : ((a n : ℕ) : ℤ) = (2 : ℤ) ^ (2 ^ n) + (2 : ℤ) ^ n - 1 := by
  unfold a
  have hp : 1 ≤ 2 ^ (2 ^ n) + 2 ^ n := by
    have hx : 0 < 2 ^ (2 ^ n) := pow_pos (by norm_num) _
    have ht : 0 < 2 ^ n := pow_pos (by norm_num) n
    omega
  rw [Nat.cast_sub hp, Nat.cast_add, Nat.cast_one]
  push_cast
  ring

lemma a_succ_eq_int (n : ℕ) :
    (a (n + 1) : ℤ) =
      (a n : ℤ) * ((2 : ℤ) ^ (2 ^ n) - (2 : ℤ) ^ n + 1) + ((2 : ℤ) ^ n) ^ 2 := by
  simp only [cast_a]
  have h2 : (2 : ℤ) ^ (2 ^ (n + 1)) = ((2 : ℤ) ^ (2 ^ n)) ^ 2 := by
    rw [show 2 ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n, pow_mul]
  have h1 : (2 : ℤ) ^ (n + 1) = (2 : ℤ) ^ n * 2 := pow_succ 2 n
  rw [h2, h1]
  ring

lemma le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hp : 0 < 2 ^ k := pow_pos (by norm_num) k
    rw [pow_succ]
    omega

lemma two_pow_mono {m n : ℕ} (h : m ≤ n) : 2 ^ m ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp
  | succ j ih =>
    have h1 : 2 ^ (m + (j + 1)) = 2 ^ (m + j) * 2 := by
      rw [show m + (j + 1) = (m + j) + 1 by omega, pow_succ]
    rw [h1]
    have hp : 0 < 2 ^ (m + j) := pow_pos (by norm_num) _
    omega

lemma two_pow_le (n : ℕ) : 2 ^ n ≤ 2 ^ (2 ^ n) :=
  two_pow_mono (le_two_pow n)

lemma a_succ_eq (n : ℕ) :
    a (n + 1) = a n * (2 ^ (2 ^ n) - 2 ^ n + 1) + (2 ^ n) ^ 2 := by
  have ht : 2 ^ n ≤ 2 ^ (2 ^ n) := two_pow_le n
  have hq : ((2 ^ (2 ^ n) - 2 ^ n + 1 : ℕ) : ℤ) =
      (2 : ℤ) ^ (2 ^ n) - (2 : ℤ) ^ n + 1 := by
    rw [Nat.cast_add, Nat.cast_sub ht, Nat.cast_one]
    push_cast
    ring
  have hcast : ((a n * (2 ^ (2 ^ n) - 2 ^ n + 1) + (2 ^ n) ^ 2 : ℕ) : ℤ) =
      (a n : ℤ) * ((2 : ℤ) ^ (2 ^ n) - (2 : ℤ) ^ n + 1) + ((2 : ℤ) ^ n) ^ 2 := by
    rw [Nat.cast_add, Nat.cast_mul, hq]
    push_cast
    ring
  have hcast' : ((a (n + 1) : ℕ) : ℤ) =
      ((a n * (2 ^ (2 ^ n) - 2 ^ n + 1) + (2 ^ n) ^ 2 : ℕ) : ℤ) := by
    rw [hcast]
    exact a_succ_eq_int n
  exact Nat.cast_injective hcast'

lemma two_pow_mod_two {k : ℕ} (hk : 0 < k) : 2 ^ k % 2 = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact Nat.dvd_iff_mod_eq_zero.mp (by rw [pow_succ]; exact dvd_mul_right 2 (2 ^ j))

lemma a_succ_mod_two (n : ℕ) : a (n + 1) % 2 = 1 := by
  unfold a
  have h1 : 2 ^ (n + 1) % 2 = 0 := two_pow_mod_two (by omega)
  have h2 : 2 ^ (2 ^ (n + 1)) % 2 = 0 := two_pow_mod_two (pow_pos (by norm_num) _)
  have hA : 0 < 2 ^ (2 ^ (n + 1)) := pow_pos (by norm_num) _
  have hB : 0 < 2 ^ (n + 1) := pow_pos (by norm_num) _
  omega

lemma coprime_a_succ_two (n : ℕ) : Nat.Coprime (a (n + 1)) 2 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hmod : a (n + 1) % 2 = 1 := a_succ_mod_two n
  have hdvd : (a (n + 1)).gcd 2 ∣ 2 := Nat.gcd_dvd_right _ _
  have hle : (a (n + 1)).gcd 2 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < (a (n + 1)).gcd 2 := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hne : (a (n + 1)).gcd 2 ≠ 2 := by
    intro h
    have h2 : 2 ∣ a (n + 1) := h ▸ Nat.gcd_dvd_left _ _
    rw [Nat.dvd_iff_mod_eq_zero] at h2
    omega
  omega

lemma gcd_a_succ (n : ℕ) : (a n).gcd (a (n + 1)) = (a n).gcd ((2 ^ n) ^ 2) := by
  have hmain := a_succ_eq n
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left _ _
    · have h1 : (a n).gcd (a (n + 1)) ∣ a (n + 1) := Nat.gcd_dvd_right _ _
      have h2 : (a n).gcd (a (n + 1)) ∣ a n * (2 ^ (2 ^ n) - 2 ^ n + 1) :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
      have h3 : (a n).gcd (a (n + 1)) ∣
          a (n + 1) - a n * (2 ^ (2 ^ n) - 2 ^ n + 1) :=
        Nat.dvd_sub h1 h2 (by rw [hmain]; omega)
      rwa [hmain, Nat.add_sub_cancel_left] at h3
  · apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left _ _
    · rw [hmain]
      exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)

lemma coprime_a_pow (n : ℕ) : Nat.Coprime (a n) ((2 ^ n) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, show (2 ^ 0) ^ 2 = 1 by norm_num]
    exact Nat.coprime_one_right _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h2 : Nat.Coprime (a (k + 1)) 2 := coprime_a_succ_two k
    have h3 : Nat.Coprime (a (k + 1)) (2 ^ (k + 1)) := h2.pow_right
    exact h3.pow_right

lemma coprime_a_succ (n : ℕ) : Nat.Coprime (a n) (a (n + 1)) := by
  rw [Nat.coprime_iff_gcd_eq_one, gcd_a_succ]
  exact Nat.coprime_iff_gcd_eq_one.mp (coprime_a_pow n)

lemma prime_a_zero : (a 0).Prime := by
  rw [a_0]
  exact Nat.prime_two

lemma prime_set_nonempty : Set.Nonempty {n : ℕ | (a n).Prime} :=
  ⟨0, prime_a_zero⟩

end OeisA119563

-- INCOMPLETE: proving that infinitely many a n are prime is an open problem.
-- The available structure (consecutive terms coprime, a n odd for n >= 1)
-- only shows that the a n have infinitely many distinct prime divisors;
-- it says nothing about primality of the terms themselves.
