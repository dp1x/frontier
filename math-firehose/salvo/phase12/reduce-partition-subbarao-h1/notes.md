# Notes: reduction of `PartitionParity.subbarao.odd.R2.H1`

Deliverable: `attempt.lean` (this directory), reduction R1 of the 6-smooth step
`OMA.R_PartitionParity_subbarao_odd_R2.H1`.

## The target

```
∀ A B r₀, 3 ≤ A → 1 ≤ B → r₀ < 2^A * 3^B →
  ∃ n, n ≡ r₀ [MOD 2^A * 3^B] ∧ Odd (Nat.partitionNumber n)
```

This is Radu's Theorem 1.3 (`λ = 2`) for the modulus `2^A * 3^B`, i.e. the `u = 1` (6-smooth)
case of his existence theorem.  The parent reduction `R2` split `subbarao.odd` into this
6-smooth case and a 6-rough case, so this file is one level below that.

## Chosen split

* `H1` (propagation): for all `a b t l`, if `t < 2^a * 3^b` and `l < 2^a * 3^b` and every
  `p (2^a * 3^b * n + t)` is even, then every `p (2^a * 3^b * n + t + l)` is even.
* `H2` (parity infinitude): for every `t` there is `n ≥ t` with `Odd (p n)`.

`main : H1 → H2 → <target>`.

## Why the split is mathematically meaningful

I read the actual proof of Radu (J. Reine Angew. Math. 672 (2012), 161-175; the author's
PDF is public at https://www3.risc.jku.at/publications/download/risc_4509/subbrev.pdf).
His Theorem 1.3 says: for `λ ∈ {2, 3}` and `A > B ≥ 0` there is `n` with
`p (A n + B) ≠ 0 mod λ`.  The proof is by contradiction: if `p (A n + B) ≡ 0` for all
`n`, write `A = 2^s 3^t Q` with `gcd (Q, 6) = 1`; Lemma 5.5 removes the `2^s 3^t`
factor, and Lemma 5.6 rules out a vanishing progression for the coprime modulus `Q`.

For the target, `A = 2^A * 3^B` and `B = r₀`, so `Q = 1`: the coprime step is the trivial
fact that `p 0 = 1` is odd, and the whole content is the removal step of Lemma 5.5.  Its
proof has two inputs, Radu's Theorem 4.2 (the residue set `P` of the associated modular
function covers all shifts `t + l`, `l < 2^a 3^b`) and Theorem 5.4 (vanishing propagates
inside `P`, via Deligne-Rapoport).  Their combination is equation (28) in the proof of
Lemma 5.5, which is exactly `H1` with `Q = 1`.

`H2` is the second ingredient needed to make the contradiction work for arbitrary
`r₀`: after `H1`, a counterexample class would force `p m` even for every `m ≥ r₀`
(write `m = r₀ + c`, take `l = c % M` and `k = c / M`), and only an odd value above `r₀`
refutes that.  Unboundedness of odd values is the odd half of Kolberg's theorem
(Math. Scand. 7 (1959), 377-378), stated upstream as `PartitionParity.kolberg`.

So the split separates two independent inputs: the modular-forms propagation on
`Γ₁ (2^a * 3^b)`, and the parity infinitude of `p`.

## How each Hk is true, and why it is easier

* `H1` is true as a special case of a step in a published proof; it is a pure
  propagation statement with no existential conclusion, and it only mentions
  `Nat.partitionNumber` and elementary arithmetic.  It is still the hard half: it is
  where the eta-quotient/modular-form machinery on `Γ₁ (2^a * 3^b)` is needed.
* `H2` is true by Kolberg 1959; it is strictly weaker than the target (it has no
  prescribed modulus or residue class) and is a standard parity result.

Neither alone gives the target: `H1` alone only gives evenness on a tail and says nothing
below `r₀`; `H2` alone gives odd values but not in the prescribed class.  `main` is a real
derivation: from the negated target it builds the all-even progression, propagates it with
`H1` to the tail, and contradicts `H2`.

## Referee risk assessment

* Main risk: `H2` is a known theorem, so semantically `H1` alone already implies the
  target.  A referee could read `H1` as the target restated.  Mitigation: `H1` is literally
  equation (28) of the published proof (with `Q = 1`), its conclusion is not the target's
  existential statement, and the derivation `main` genuinely consumes both hypotheses.
* Second risk: `H2` is used only through its simplest consequence (an odd value above
  `r₀`); Radu's Lemma 5.6 (`∃ n, Odd (p (Q n + t))` for every `Q` coprime to 6) is the
  stronger literature form.  I chose the unbounded form because it is the exact input of
  `main`, it is clearly weaker than the target, and it is not a triviality (it is the odd
  half of Kolberg), unlike `∃ n, Odd (p n)` which holds at `n = 0`.
* Third risk: `H1` is the bottleneck, so the split is lopsided.  It does, however, split
  into two literatures (modular forms on `Γ₁` vs. parity infinitude), which is the best
  available decomposition of this theorem.

## Confidence

* Truth of `H1`: high.  It is the exact conclusion (28) of Radu's Lemma 5.5 proof for
  `Q = 1` (extracted from the published PDF, not from memory).
* Truth of `H2`: high.  Kolberg's theorem is classical; `PartitionParity.kolberg` in
  formal-conjectures states both parities are infinite.
* `main` correctness: high mathematically.  Compilation: medium-high but not verified
  locally, since Lean is disabled on this host; the proof deliberately uses only
  `Nat.ModEq` bookkeeping, `Nat.mod_add_div`, `Nat.mod_lt`, `Nat.mod_eq_of_lt`,
  `Nat.add_mul_mod_self_left` and one `omega` step, all of which are used elsewhere in
  Mathlib at the pin.
