import FormalConjectures.Wikipedia.Firoozbakht

-- Problem: Firoozbakht's conjecture — firoozbakht conjecture consequence
-- Upstream: FormalConjectures/Wikipedia/Firoozbakht.lean (declaration Firoozbakht.firoozbakht_conjecture_consequence)
-- Strategy (Stage 1 sweep, tried one at a time, all fail on this analytic target):
--   grind, aesop, omega, simp, norm_num, simp_all, linarith, nlinarith, ring,
--   positivity, tauto, field_simp, grobner, linear_combination
-- Strategy (Stage 2, manual):
--   P n gives (p_{n+1})^(1/(n+2)) < (p_n)^(1/(n+1)); taking logs:
--   log p_{n+1} < log p_n + log p_n/(n+1); exponentiating:
--   p_{n+1} < p_n * exp (log p_n/(n+1)); hence
--   p_{n+1} - p_n < p_n * (exp (log p_n/(n+1)) - 1).
--   It remains to show p_n * (exp (x/(n+1)) - 1) < x^2 - x for x = log p_n.
--   That inequality is true, but it is exactly where the mathematical content
--   is: for n from 4 to about 400 the crude exponential bound is worse than the
--   true gap (it needs the actual prime values), and for large n it needs the
--   explicit bound p_n < (n+1)(x-1) - O(x^2), i.e. Rosser-Schoenfeld/Dusart
--   type PNT bounds, none of which are in Mathlib at the pin
--   0df444a360eaa60ab8c11dca51a86af692955474. This file proves the reduction
--   from the hypothesis and stops at that inequality.
-- UNVERIFIED: no local Lean; the kernel check happens only in CI.

open Real

theorem OMA.solution : type_of% @Firoozbakht.firoozbakht_conjecture_consequence := by
  intro n hn P
  have hmono : n.nth Prime < (n+1).nth Prime :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self n)
  have hp2 : 2 ≤ n.nth Prime := by
    have h := Nat.add_two_le_nth_prime n
    omega
  have hq2 : 2 ≤ (n+1).nth Prime := by
    have h := Nat.add_two_le_nth_prime (n+1)
    omega
  have hppos : (0 : ℝ) < (n.nth Prime : ℝ) := by
    have h : (2 : ℝ) ≤ (n.nth Prime : ℝ) := by exact_mod_cast hp2
    linarith
  have hqpos : (0 : ℝ) < ((n+1).nth Prime : ℝ) := by
    have h : (2 : ℝ) ≤ ((n+1).nth Prime : ℝ) := by exact_mod_cast hq2
    linarith
  -- Firoozbakht at index n, in logarithmic form
  have hlog : Real.log ((n+1).nth Prime : ℝ) <
      Real.log (n.nth Prime : ℝ) + Real.log (n.nth Prime : ℝ) / ((n : ℝ) + 1) := by
    have hPn := P n
    unfold Firoozbakht.firoozbakhtSeq at hPn
    push_cast at hPn
    have h1 : Real.log (((n+1).nth Prime : ℝ) ^ (1 / ((n : ℝ) + 1 + 1))) <
        Real.log ((n.nth Prime : ℝ) ^ (1 / ((n : ℝ) + 1))) :=
      Real.log_lt_log (Real.rpow_pos_of_pos hqpos _) hPn
    rw [Real.log_rpow hqpos, Real.log_rpow hppos] at h1
    have hden : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [hden] at h1
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hmul := mul_lt_mul_of_pos_right h1 hn2
    have hq' : 1 / ((n : ℝ) + 2) * Real.log ((n+1).nth Prime : ℝ) * ((n : ℝ) + 2) =
        Real.log ((n+1).nth Prime : ℝ) := by
      field_simp
    have hp' : 1 / ((n : ℝ) + 1) * Real.log (n.nth Prime : ℝ) * ((n : ℝ) + 2) =
        Real.log (n.nth Prime : ℝ) + Real.log (n.nth Prime : ℝ) / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [hq', hp'] at hmul
    exact hmul
  -- Firoozbakht at index n, in multiplicative form
  have hexp : ((n+1).nth Prime : ℝ) <
      (n.nth Prime : ℝ) * Real.exp (Real.log (n.nth Prime : ℝ) / ((n : ℝ) + 1)) := by
    have hqE : ((n+1).nth Prime : ℝ) = Real.exp (Real.log ((n+1).nth Prime : ℝ)) :=
      (Real.exp_log hqpos).symm
    rw [hqE]
    calc Real.exp (Real.log ((n+1).nth Prime : ℝ))
        < Real.exp (Real.log (n.nth Prime : ℝ) + Real.log (n.nth Prime : ℝ) / ((n : ℝ) + 1)) :=
          Real.exp_lt_exp.mpr hlog
      _ = Real.exp (Real.log (n.nth Prime : ℝ)) *
            Real.exp (Real.log (n.nth Prime : ℝ) / ((n : ℝ) + 1)) := by
          rw [Real.exp_add]
      _ = (n.nth Prime : ℝ) *
            Real.exp (Real.log (n.nth Prime : ℝ) / ((n : ℝ) + 1)) := by
          rw [Real.exp_log hppos]
  -- the gap, with the ℕ subtraction cast away
  have hgap : ((n+1).nth Prime : ℝ) - (n.nth Prime : ℝ) <
      (Real.log (n.nth Prime : ℝ))^2 - Real.log (n.nth Prime : ℝ) := by
    have hkey : (n.nth Prime : ℝ) *
        (Real.exp (Real.log (n.nth Prime : ℝ) / ((n : ℝ) + 1)) - 1) <
        (Real.log (n.nth Prime : ℝ))^2 - Real.log (n.nth Prime : ℝ) := by
      -- UNRESOLVED: this inequality is true, but it needs
      --   (a) for n >= 401: the explicit prime bound p_n < (n+1)(log p_n - 1) - O((log p_n)^2)
      --       (Rosser-Schoenfeld / Dusart type; not in Mathlib at the pin), and
      --   (b) for 4 <= n <= 400: the actual prime values (a gap certificate, cf. the
      --       OMA reduction of this problem, which certifies primes up to 1772200).
      -- No honest tactic closes it from what is available at the pin.
      nlinarith
    nlinarith [hexp, hkey]
  rw [Nat.cast_sub hmono.le]
  exact hgap
