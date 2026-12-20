# Reduction notes: `PerfectNumbers.odd_perfect_number.lower_bound.R2.H2`

- File: `attempt.lean`
- Namespace: `OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1`
- Parent reduction: `OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2`
  (vendored from `math-firehose/lean/oma/reductions/PerfectNumbers.odd_perfect_number.lower_bound.R2.lean`,
  credit in that file: `@bigdegenenergy`)
- Original statement: `PerfectNumbers.odd_perfect_number.lower_bound`
  (formal-conjectures pin `9097e2f`): for odd perfect `n`, `n > 10^1500` and
  `n.primeFactorsList.length >= 101`. Reference: Ochem–Rao, *Odd perfect numbers
  are greater than 10^1500*, Math. Comp. 81 (2012).

Target of this step (the parent's `H2`):

```
∀ n : Nat, Odd n → Perfect n → (¬ 3 ∣ n ∨ 9 ∣ n) → n > 10^1500 ∧ n.primeFactorsList.length ≥ 101
```

## The split

The shared structure is Euler's decomposition of an odd perfect number
(`n = q^k * m^2`, `q` prime, `q % 4 = 1`, `k % 4 = 1`, `q ∤ m`).

- `H1`: Euler's decomposition exists for every odd perfect `n`.
- `H2`: the size bound, transported to the components: `10^1500 < q^k * m^2`.
- `H3`: the factor-count bound, transported to the components:
  `101 ≤ k + 2 * m.primeFactorsList.length`.

`main` does two things:

1. It applies the Euler decomposition (`H1`) to the given `n`.
2. It reassembles the two bounds. The size bound is immediate from `H2` and
   `n = q^k * m^2`. For the count, it proves
   `cardFactors (q^k * m^2) = k + 2 * cardFactors m` from multiplicativity of
   `cardFactors` (the Euler prime contributes `k`, the square part `m^2`
   contributes twice the factors of `m`), which turns `H3` into
   `n.primeFactorsList.length ≥ 101`. The helper `m ≠ 0` is derived from
   `Odd n` and `n = q^k * m^2`, since `m = 0` would force `n = 0`.

## Why this is (and is not) genuine

Genuine parts:

- `H1` is a different theorem from the target: formal-conjectures itself lists
  `PerfectNumbers.odd_perfect_number.euler_form` as a separate solved statement.
  It is a real, reusable subgoal (at the pin it is still `sorry`, so it cannot be
  cited inside a proof; it can only be a step).
- `H3` is not a paraphrase of the count bound: it exhibits the exponent
  arithmetic. Every odd perfect number has exactly one odd exponent (`k`), and
  all other exponents are even, so the factor count is `k` plus twice a count.
  This is the structure that a count proof has to exploit.
- Both quantitative hypotheses are stated on the same objects `q`, `k`, `m`, so
  the size and the count are separated while sharing the decomposition.

Limits (honest):

- Once `H1` is assumed, `H2` and `H3` are *equivalent* to the two target
  conjuncts (the Euler decomposition is unique: `k` is odd, hence `q` is the only
  prime with odd exponent in `n`, and `m` is determined by `n = q^k * m^2`).
  So this split introduces no strengthening, but it also does not by itself
  reduce the quantitative difficulty of Ochem–Rao; it isolates the structural
  theorem and the count bookkeeping.
- The stronger style of split suggested for this phase, a common lower bound on
  the radical or the number of distinct primes implying both bounds, does not
  seem sound at the current state of knowledge:
  - a factor-count bound cannot imply the size bound: the smallest odd number
    with 101 prime factors is `3^101`, about `10^48`, far below `10^1500`;
  - `rad n > 10^1500` would be a strict strengthening of the size bound
    (`rad n ≤ n` for `n > 0`); the published result bounds `n`, not `rad n`,
    and I have no source showing the radical bound;
  - a lower bound of 101 on the number of *distinct* prime factors is not
    known: the 101 in the target counts factors with multiplicity, and the
    literature's bounds on the number of distinct prime factors are much
    smaller.

## Truth of the hypotheses

- `H1`: true, Euler's theorem (18th century). It is the same content as
  `PerfectNumbers.odd_perfect_number.euler_form` at the pin, marked
  `research solved` there. There is a formal proof of that statement upstream
  (linked from formal-conjectures to an external repository), but at the pin it
  is `sorry`, so it is not usable as a premise in a proof.
- `H2`: true exactly when the target's size bound is true. Given `H1`, any
  `q, k, m` satisfying the premises are the Euler data of `n`, so
  `q^k * m^2 = n > 10^1500`. It is not a strengthening of the target: it has
  extra premises.
- `H3`: true exactly when the target's count bound is true, for the same reason,
  using `cardFactors (q^k * m^2) = k + 2 * cardFactors m` and `m ≠ 0`.
- Both are consequences of the known Ochem–Rao result; neither is independently
  established in the literature in this exact form.

## Referee risk

- High: a referee may call `H2`/`H3` cosmetic rewrites of the two conjuncts.
  The only genuinely new subgoal is `H1`, and `H1` is a known theorem rather
  than part of the Ochem–Rao difficulty. If the requirement is a split that
  strictly reduces the quantitative work, this reduction does not meet it.
- Medium: the premises of `H2`/`H3` repeat the data produced by `H1`. They do not
  mention `H1` by name (they are implications over explicit parameters), but a
  strict reader may find the overlap inelegant.
- Low: `H1` is a strengthening of what the step needs (it has no `3`-divisibility
  premise), but it is a true known theorem, so it is not an unprovable
  strengthening.
- The parent step's `3`-divisibility premise is kept in `H2`/`H3` and is unused
  by `main`; the bounds hold for all odd perfect numbers, so no case analysis on
  it is needed.

## Confidence

- `main` compiles: fairly high (~0.85), but it was **not** machine-checked:
  local Lean is disabled for this session, so the first kernel check will be in
  CI. The risky points are the exact names
  `ArithmeticFunction.cardFactors_apply`, `cardFactors_mul`,
  `cardFactors_apply_prime_pow`, `cardFactors_pow` (checked against the pinned
  Mathlib source `Mathlib/NumberTheory/ArithmeticFunction/Misc.lean`), the
  backward rewrite `← cardFactors_apply`, and the small arithmetic steps
  (`pow_pos`, `Nat.pos_of_ne_zero`, `omega`, `ring`, `norm_num`).
- `H1` provable: high in principle (known theorem; a formal proof exists upstream
  for the same statement), though not at the pin.
- `H2`, `H3` provable in practice: low. They carry essentially all of the
  Ochem–Rao computation and are as hard as the original known result.
- Axiom use: no `sorry`, `admit`, `axiom`, `native_decide`, `#eval`, and no
  double quotes; `main` should depend only on the allowed axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
