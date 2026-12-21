import Mathlib

/-!
# A224316: permutations with `P_{id,w}(1) ≤ 3` and pattern avoidance

Source: https://oeis.org/A224316

A224316 counts the permutations `w ∈ S_n` whose Kazhdan–Lusztig polynomial satisfies
`P_{id,w}(1) ≤ 3`: `1, 2, 6, 24, 119, 654, 3622, …`. The entry says that this family is closed under
taking patterns (Billey–Braden, Transform. Groups 8 (2003)) and that it is conjectured, by Billey and
Weed, to be characterized by a finite set of patterns. In the appendix by Billey and Weed to
A. Woo, *Permutations with Kazhdan–Lusztig polynomial `P_{id,w}(q) = 1 + q^h`* (Electron. J.
Combin. 16(2) (2009), R10), the sets `KL_m = {w : P_{id,w}(1) ≤ m}` are shown to be characterized by
pattern avoidance, `KL_1` and `KL_2` by finitely many patterns (2 and 66), and they ask whether every
`KL_m` is characterized by finitely many patterns.

`main` states the conjecture for `m = 3`: there is a finite set `F` of permutations (of various
sizes) such that, for every `n` and every `w ∈ S_n`, `P_{id,w}(1) ≤ 3` holds exactly when `w` avoids
every pattern in `F`. A disproof shows that the minimal permutations with `P_{id,w}(1) > 3` (in the
pattern order) form an infinite set.

Formalization. Permutations of `Fin n` act as functions, `w * v = w ∘ v`, and `w` is identified with
its one-line notation `w(0) w(1) ⋯ w(n-1)`. The Coxeter generators of `S_n` are the adjacent
transpositions, the length `ℓ(w)` is the number of inversions, and right multiplication by an
adjacent transposition swaps two neighbouring entries. The Bruhat order is given by the tableau
criterion (Björner–Brenti, *Combinatorics of Coxeter Groups*, Theorem 2.1.5): `x ≤ w` iff for all
`i, k` the number of positions `j < i` with `x(j) ≥ k` is at most the same number for `w`.

The `R`-polynomials are the unique family with `R_{u,w} = 0` unless `u ≤ w`, `R_{w,w} = 1`, and,
for every right descent `s` of `w` (`ℓ(ws) < ℓ(w)`), `R_{u,w} = R_{us,ws}` if `ℓ(us) < ℓ(u)` and
`R_{u,w} = (q - 1) R_{u,ws} + q R_{us,ws}` otherwise (Björner–Brenti, Theorem 5.1.1). Given them, the
Kazhdan–Lusztig polynomials are the unique family with `P_{u,w} = 0` unless `u ≤ w`, `P_{w,w} = 1`,
`deg P_{u,w} ≤ (ℓ(w) - ℓ(u) - 1)/2` for `u < w`, and
`q^{ℓ(w)-ℓ(u)} P_{u,w}(q⁻¹) = ∑_{u ≤ z ≤ w} R_{u,z}(q) P_{z,w}(q)` for `u ≤ w`
(Björner–Brenti, Theorem 5.1.4). The left side is `Polynomial.reflect (ℓ(w) - ℓ(u)) P_{u,w}`, and
the sum may run over all `z`, since `R_{u,z} P_{z,w} = 0` unless `u ≤ z ≤ w`. Both families exist and
are unique, so quantifying over all families satisfying these conditions is the same as speaking of
the Kazhdan–Lusztig polynomials. A permutation `v ∈ S_m` occurs as a pattern in `w ∈ S_n` when some
increasing map `f : Fin m → Fin n` has `v(a) < v(b) ↔ w(f a) < w(f b)` for all `a, b`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_oeis_a224316

open Polynomial

def length {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ w p.2 < w p.1)).card

def BruhatLE {n : ℕ} (x w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i k : ℕ, ((Finset.univ : Finset (Fin n)).filter (fun j => j.val < i ∧ k ≤ (x j).val)).card ≤
    ((Finset.univ : Finset (Fin n)).filter (fun j => j.val < i ∧ k ≤ (w j).val)).card

def IsSimpleTransposition {n : ℕ} (s : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j : Fin n, j.val = i.val + 1 ∧ s = Equiv.swap i j

def IsRPolynomials {n : ℕ} (R : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℤ[X]) : Prop :=
  (∀ u w, ¬ BruhatLE u w → R u w = 0) ∧ (∀ w, R w w = 1) ∧
    ∀ u w s, IsSimpleTransposition s → length (w * s) < length w →
      R u w = if length (u * s) < length u then R (u * s) (w * s)
        else (X - 1) * R u (w * s) + X * R (u * s) (w * s)

def IsKLPolynomials {n : ℕ} (R P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℤ[X]) : Prop :=
  (∀ u w, ¬ BruhatLE u w → P u w = 0) ∧ (∀ w, P w w = 1) ∧
    (∀ u w, BruhatLE u w → u ≠ w → 2 * (P u w).natDegree + 1 ≤ length w - length u) ∧
      ∀ u w, BruhatLE u w →
        reflect (length w - length u) (P u w) = ∑ z, R u z * P z w

def ContainsPattern {m n : ℕ} (w : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin m)) : Prop :=
  ∃ f : Fin m ↪o Fin n, ∀ a b : Fin m, v a < v b ↔ w (f a) < w (f b)

theorem main : ∃ F : Finset (Σ m : ℕ, Equiv.Perm (Fin m)),
    ∀ (n : ℕ) (R P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℤ[X]),
      IsRPolynomials R → IsKLPolynomials R P →
        ∀ w : Equiv.Perm (Fin n), ((P 1 w).eval 1 ≤ 3 ↔ ∀ v ∈ F, ¬ ContainsPattern w v.2) := by
  sorry

end OMA.S_oeis_a224316
