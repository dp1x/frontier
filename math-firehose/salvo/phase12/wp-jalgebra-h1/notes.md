# wp-journal-of-algebra.R1.H1 - prover notes

Target: `OMA.R_wp_journal_of_algebra_R1.H1`
Source: `math-firehose/salvo/phase12/sources/wp-journal-of-algebra.R1.lean`
(vendored at `math-firehose/lean/oma/reductions/wp-journal-of-algebra.R1.lean`).
Base statement: `wp-journal-of-algebra.lean` (OMA statement module, fetched from
the OMA upstream cache for this session; it is not vendored in the repo).

## Back-translation

`H1` is the genus-0 half of the Guralnick-Thompson statement about monodromy
groups of branched covers:

> There is a constant `N` such that, for every `n >= 5`, every `r >= 3` and every
> genus-0 system `x_1, ..., x_r` of permutations of `Fin n`, every finite simple
> nonabelian group `S` that is a composition factor of the monodromy group
> `G = <x_1, ..., x_r>` and is not isomorphic to an alternating group satisfies
> `|S| <= N`.

Unpacked definitions (from the fetched statement file):

```lean
def IsCompositionFactor (S : Type) [Group S] {G : Type} [Group G] (H : Subgroup G) : Prop :=
  exists (K : Subgroup G) (L : Subgroup K) (_ : L.Normal), K <= H and
    (K.subgroupOf H).IsSubnormal and IsSimpleGroup (K / L) and
    Nonempty ((K / L) ~=* S)

def ind {n} (x : Equiv.Perm (Fin n)) : Nat := x.cycleType.sum - x.cycleType.card

def IsGenusSystem (g n r : Nat) (x : Fin r -> Equiv.Perm (Fin n)) : Prop :=
  (forall i, x i != 1) and (List.ofFn x).prod = 1 and
    (forall a b, exists sigma in closure (range x), sigma a = b) and
    sum i, ind (x i) = 2 * (n + g - 1)
```

So `IsGenusSystem 0 n r x` is: all `x i` nonidentity, product one, the generated
group transitive, and the Riemann-Hurwitz formula `sum ind(x i) = 2(n-1)`.
`alternatingGroup (Fin m)` is Mathlib's alternating subgroup of
`Equiv.Perm (Fin m)`.

This is the `g = 0` instance of the parent conjecture
(`OMA.S_wp_journal_of_algebra.main`, which is `sorry` upstream); `H2` is the
`g >= 1` half. The reduction's own docstring attributes `H1` to
Guralnick-Thompson (J. Algebra 131, 1990) and Frohardt-Magaard (Ann. of Math.
154, 2001). I could not verify that attribution online in this session (web
search was unavailable); it is recorded as the reduction's provenance, not as
an independently checked citation.

## What Mathlib at the pin can actually give

The only bound available from the definitions is the factorial one, which is
already a private lemma of the reduction
(`card_le_factorial_of_isCompositionFactor`):

* `IsCompositionFactor S H` gives `S ~= K/L` with `K <= H <= Equiv.Perm (Fin n)`;
* `|K/L|` divides `|K|` and `|K|` divides `|H|` divides `|Equiv.Perm (Fin n)| = n!`;
* hence `Nat.card S <= n!`.

`attempt.lean` re-proves that bound in the `H1` context, without using any of
the reduction's private names.

That is not enough for `H1`: `n` is universally quantified and the axioms do
not bound it. `ind x >= 1` for `x != 1` gives only `r <= 2n - 2`, i.e. a lower
bound `n >= (r+2)/2`, while `ind x <= n - 1` gives no upper bound at all.
Genus-0 systems exist in every degree `n >= 3`: take
`x 0 = (1 2 ... n)`, `x 1 = (1 2)`, `x 2 = (x 0 * x 1)⁻¹`. The product is one,
`x 0` is an `n`-cycle so the group is transitive, and the cycle indices are
`n-1`, `1`, `n-2`, summing to `2n-2` (here `x 0 * x 1` is an `(n-1)`-cycle times
a fixed point). So `|S| <= n!` can never be turned into a single constant `N`
without a real theorem bounding the non-alternating simple factors (in this
family the monodromy is `S n`, whose composition factors are alternating and
cyclic, so it does not yet violate `H1`).

## Why the target is not reachable here

`H1` is precisely the hard, classification-dependent part of the
Guralnick-Thompson theorem: for genus-0 systems, the primitive monodromy
groups that are not alternating/symmetric must come from a finite list. The
proof in the literature uses CFSG (via the O'Nan-Scott reduction and the
classification of primitive groups with a genus-0 tuple). Mathlib at the pin
has:

* no CFSG / classification of finite simple groups;
* no O'Nan-Scott reduction;
* even the prime-cycle version of Jordan's theorem is a `proof_wanted` in
  `Mathlib/GroupTheory/GroupAction/Jordan.lean` (the swap and 3-cycle cases are
  proved).

No `exact?`-style automation can close a goal whose content is a deep
classification theorem, and the uniform-in-`n` quantifier is exactly what
defeats the only elementary bound.

## Lower bound evidence for N

`N` cannot be small: take `n = 7`, `r = 3`, `S = G = PSL(2,7)` acting on the
7 points of the Fano plane, with the Klein-quartic triple of orders 2, 3, 7 and
product 1. Its cycle-index sum is `2 + 4 + 6 = 12 = 2(7-1)`, the action is
2-transitive, and `PSL(2,7)` is simple nonabelian of order 168 and is not an
alternating group (`|A_m|` is 60, 360, 2520, >= 20160 for `m = 5, 6, 7, >= 8`).
So any `N` proving `H1` must satisfy `N >= 168`. (Hand-checked; not formalized.)

## Tactics tried (Stage 1)

Local Lean is disabled on this host, so nothing could be run. Reasoned
applicability:

* `grind`, `aesop`, `simp`, `simp_all`, `tauto`: the goal after `intro` is
  `exists N, forall ...` with a bound that is uniform in `n`; there is no
  hypothesis to rewrite with and no decision procedure for the classification.
* `omega`, `norm_num`, `linarith`, `nlinarith`, `positivity`, `ring`: only
  arithmetic goals; the only arithmetic facts available are `r <= 2n-2` and
  `|S| <= n!`, neither of which bounds `|S|` uniformly.
* `exact?` / `apply?` against the imported reduction: the only declaration
  that implies `H1` is the parent `OMA.S_wp_journal_of_algebra.main`, which is
  proved by `sorry` upstream and would inject `sorryAx` (the axiom gate would
  reject it).

## The `type_of%` template

`H1` is a `def : Prop`, not a theorem. Consequently `type_of% @H1` is `Prop`
itself, so a file of the literal shape
`theorem OMA.solution : type_of% @H1 := ...` only has to produce *some*
proposition and would not prove `H1`. The upstream step skeleton uses the
honest form `theorem OMA.solution : OMA.R_wp_journal_of_algebra_R1.H1`.
I did not exploit the `type_of%` loophole; `attempt.lean` contains an honest
partial result instead.

## Confidence

* That `H1` is not provable from the pinned Mathlib without formalizing the
  classification-based theorem: high (> 95%).
* That `H1` is true as a mathematical statement: high, on the strength of the
  cited literature (not independently verified here).
* No counterexample to `H1` was found; the low-degree systems above are
  consistent with it.

## Remaining goal

Formalize the genus-0 case of Frohardt-Magaard: classify the primitive
monodromy groups of genus-0 systems with a nonalternating simple composition
factor, or at least reduce `H1` to a finite list of almost-simple groups. That
is a research-scale formalization and requires a full CFSG development, which
the pin does not have.

## Files

* `attempt.lean`: the factorial bound `Nat.card S <= n.factorial` for a
  composition factor of a subgroup of `Equiv.Perm (Fin n)`, specialized to the
  `H1` hypotheses. It does **not** prove `H1`.
