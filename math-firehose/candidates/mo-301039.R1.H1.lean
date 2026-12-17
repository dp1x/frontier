-- Phase 7 pilot staged candidate (helpers only, main theorem NOT proved).
-- Derived from attempts/mo-301039.R1.H1-decomp.lean by removing the
-- OMAReductions import, which does not exist in math-firehose/lean yet
-- (known CI gap, see lean/README.md). Exact-format attempt stays in
-- candidates/attempts/. H1 itself is OPEN (least-nonresidue obstruction);
-- this file must not be submitted upstream as a proof.
import Mathlib

-- Status: decomposition artifact only. No main solution theorem is included.
-- This file was not compiled in the producing session; no local Lean toolchain was used.

-- DECOMPOSITION:
-- Step 1 (reduction, formalized below for a fixed witness):
--   For fixed p and q, H1 only needs one pair k, m with
--   s = Nat.centralBinom k + Nat.centralBinom m, s < p, and
--   ((s : ZMod p)) ^ ((p - 1) / q) ≠ 1.
--   mo301039_exists_of_witness packs such a pair into the existential in H1.
--   mo301039_pow_div_ne_one_of_pow_ne_one is a weaker test: if the full
--   power a ^ (p - 1) is not 1, then the smaller power is also not 1.
--   That weaker test alone does not settle the intended witness condition
--   in general, because the converse direction is the hard content.
--
-- Step 2 (exact missing ingredient, breaks_at):
--   Missing lemma needed: for every prime p ≠ 2 and every prime q with
--   q ∣ p - 1, there exist k, m such that s = Nat.centralBinom k +
--   Nat.centralBinom m satisfies s < p and
--   ((s : ZMod p)) ^ ((p - 1) / q) ≠ 1.
--   Equivalently, the sparse set of such sums below p is not wholly
--   contained in the kernel of the character given by a ↦ a ^ ((p - 1) / q)
--   on nonzero residues mod p. The special case q = 2 is the statement that
--   this sparse set contains a quadratic nonresidue mod p.
--
-- Step 3 (what a complete proof would need):
--   - A least-nonresidue bound for the sparse set above, or an elementary
--     construction of a witness in the sparse set for each prime q dividing
--     p - 1. Standard interval bounds of Vinogradov or Burgess type do not
--     directly apply, because the available integers below p are only the
--     sums of two central binomial terms, O((log p)^2) many pairs crudely,
--     rather than every integer in an interval.
--   - Treatment of small q uniformly, in particular q = 2, plus treatment
--     of the remaining large q cases and finitely many small p.
--   - A cast-nonzero step for a chosen sum: from 0 < s < p and primality
--     of p, obtain (s : ZMod p) ≠ 0. This step is elementary but is not
--     proved here, since exact Mathlib lemma names were not guessed.
--   - A character-sum or algebraic argument over the sparse set, strong
--     enough to exclude the possibility that every such sum below p lies
--     in the kernel above.

theorem mo301039_centralBinom_zero : Nat.centralBinom 0 = 1 := rfl

theorem mo301039_centralBinom_one : Nat.centralBinom 1 = 2 := rfl

theorem mo301039_centralBinom_two : Nat.centralBinom 2 = 6 := rfl

theorem mo301039_centralBinom_three : Nat.centralBinom 3 = 20 := rfl

theorem mo301039_sum_00 : Nat.centralBinom 0 + Nat.centralBinom 0 = 2 := rfl

theorem mo301039_sum_01 : Nat.centralBinom 0 + Nat.centralBinom 1 = 3 := rfl

theorem mo301039_sum_02 : Nat.centralBinom 0 + Nat.centralBinom 2 = 7 := rfl

theorem mo301039_sum_03 : Nat.centralBinom 0 + Nat.centralBinom 3 = 21 := rfl

theorem mo301039_sum_11 : Nat.centralBinom 1 + Nat.centralBinom 1 = 4 := rfl

theorem mo301039_sum_12 : Nat.centralBinom 1 + Nat.centralBinom 2 = 8 := rfl

theorem mo301039_sum_13 : Nat.centralBinom 1 + Nat.centralBinom 3 = 22 := rfl

theorem mo301039_sum_22 : Nat.centralBinom 2 + Nat.centralBinom 2 = 12 := rfl

theorem mo301039_sum_23 : Nat.centralBinom 2 + Nat.centralBinom 3 = 26 := rfl

theorem mo301039_sum_33 : Nat.centralBinom 3 + Nat.centralBinom 3 = 40 := rfl

theorem mo301039_sum_03_lt_of_gt {p : ℕ} (hp : 21 < p) :
    Nat.centralBinom 0 + Nat.centralBinom 3 < p := by
  rw [mo301039_sum_03]
  exact hp

theorem mo301039_sum_33_lt_of_gt {p : ℕ} (hp : 40 < p) :
    Nat.centralBinom 3 + Nat.centralBinom 3 < p := by
  rw [mo301039_sum_33]
  exact hp

theorem mo301039_exists_of_witness {p q k m : ℕ}
    (hlt : Nat.centralBinom k + Nat.centralBinom m < p)
    (hne : ((Nat.centralBinom k + Nat.centralBinom m : ℕ) : ZMod p) ^
      ((p - 1) / q) ≠ 1) :
    ∃ kk mm : ℕ, Nat.centralBinom kk + Nat.centralBinom mm < p ∧
      ((Nat.centralBinom kk + Nat.centralBinom mm : ℕ) : ZMod p) ^
        ((p - 1) / q) ≠ 1 :=
  ⟨k, m, hlt, hne⟩

theorem mo301039_pow_eq_one_of_pow_div_eq_one {p q : ℕ} (hq : q ∣ p - 1)
    {a : ZMod p} (ha : a ^ ((p - 1) / q) = 1) : a ^ (p - 1) = 1 := by
  have hdecomp : p - 1 = ((p - 1) / q) * q := (Nat.div_mul_cancel hq).symm
  rw [hdecomp, pow_mul, ha, one_pow]

theorem mo301039_pow_div_ne_one_of_pow_ne_one {p q : ℕ} (hq : q ∣ p - 1)
    {a : ZMod p} (ha : a ^ (p - 1) ≠ 1) : a ^ ((p - 1) / q) ≠ 1 :=
  fun h => ha (mo301039_pow_eq_one_of_pow_div_eq_one hq h)
