# DiophantineTuple.noIntegralDiophantineFiveTuple.R1.H2.R1.H1

**Verdict: stopped -- the target needs the unique-extension property of
Diophantine triples (the strong Diophantine 5-tuple conjecture), which is open
at the pin. No proof of the target is submitted.**

## 1. Target and exact statement form

- Target: the step target `H1` of
  `math-firehose/lean/oma/reductions/DiophantineTuple.noIntegralDiophantineFiveTuple.R1.H2.R1.lean`
  (def at lines 369-378), declared `def H1 : Prop`, not a theorem.
- Because `H1` is a definition, `type_of% @OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1.H1`
  is `Prop`, and a literal reading of the template would be vacuous. For step
  targets the OMA guard takes the proposition itself
  (`#oma_guard proof OMA.solution H1`; see `oma-guard/oma_guard.lean` lines
  14-15 and `lean/README.md` lines 9-10). The exact deliverable statement is:

  ```
  theorem OMA.solution : OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1.H1 := by ...
  ```

- Upstream status: `R:\firehose\api-cache\live\problems\DiophantineTuple.noIntegralDiophantineFiveTuple.R1.H2.R1.H1.json`
  records `solved: false`, `refuted: false`. The phase-12 gate
  (`assignment-gate.json`) established only that no open PR duplicates it
  (clean), not that it is provable.

## 2. Back-translation

`H1` says: for `0 < a < b`, `3 ≤ b`, `2 ≤ r`, `a * b + 1 = r ^ 2`, `c = a + b + 2 * r`,
and `c * d + 1 = z ^ 2` with

- `b + c + 2 * (b + r) ≤ d`,
- `d ≠ 4 * r * (a + r) * (b + r)`,
- `c + d + 2 * z ≤ e`,
- at least 3 of `{a, b, c, d, e}` divisible by 4 and at least 3 divisible by 3,

the set `{a, b, c, d, e}` is not an integral Diophantine tuple.

Assume for contradiction that it is one. Then:

- `a < b < c < d < e` (from `c = a + b + 2r`, the bound on `d`, and the bound on `e`).
- `c * d + 1 = z ^ 2` is one of the required square conditions, and the two
  inequality hypotheses are exactly the Euler-Jones bounds of the triples
  `{b, c, d}` and `{c, d, e}` (the source proves `euler_jones_bound`; with
  `b * c + 1 = (b + r) ^ 2` in the Euler branch the first bound is
  `b + c + 2 * (b + r) ≤ d`).
- The two divisibility-count hypotheses are also automatic for a Diophantine
  5-tuple (the source proves `card_div_four_ge_three` and
  `card_div_three_ge_three`).

So, after removing hypotheses that are consequences of the Diophantine
assumption, `H1` is exactly the statement that **the Euler triple**
`{a, b, a + b + 2r}` **has no extension `d > c` other than the regular one**
`d = 4 * r * (a + r) * (b + r)` (and then no fifth element on top). The
`e`-part is a second extension of the same triple, so the content is the
unique-extension property above the maximum.

## 3. The arithmetic identity found

Let `{a, b, c, d}` be a Diophantine quadruple and put `a * b + 1 = r ^ 2`,
`c * d + 1 = z ^ 2`. A direct expansion gives (over `ℤ`, avoiding truncated
subtraction)

```
(a + b - c - d)^2 - 4 * (a*b + 1) * (c*d + 1) = d * (d - 4*r*(a + r)*(b + r))
```

when `c = a + b + 2 * r`. Indeed the left-hand side equals
`(d + 2r)^2 - 4r^2 (cd + 1) = d (d + 4r - 4r^2 c)`, and
`4r^2 c - 4r = 4r (a + r)(b + r)` because
`r c - 1 = r(a + b + 2r) - 1 = ab + ra + rb + 2r^2 - 1 = 2ab + ra + rb + 1
= ab + ra + rb + r^2 = (a + r)(b + r)` (using `r^2 = ab + 1` twice).

Consequences:

- Since the left-hand side is `(a + b - c - d)^2 - (2 r z)^2`, the quadruple is
  regular (`d = d+`) exactly when `d = 4 * r * (a + r) * (b + r)`; the
  hypothesis `d ≠ 4 * r * (a + r) * (b + r)` says the quadruple is irregular.
- The classical twins are `d± = a + b + c + 2abc ± 2rst` with `s = a + r`,
  `t = b + r`, and `d+ * d- = (c - a - b)^2 - 4(ab + 1)`. In the Euler branch
  `c - a - b = 2r`, so `d+ * d- = 0`: the smaller twin is `0` (not a valid
  element) and `d+ = 4rst` is the only positive twin. The target asks to rule
  out any further extension.

## 4. Why it is not provable now (the key point)

- `H1` is a consequence of `∀ a b c, HasUniqueExtension a b c`, the strong
  Diophantine 5-tuple conjecture, listed as research open in
  `FormalConjectures.Wikipedia.DiophantineTuple` (`hasUniqueExtension_of_forall`).
  Proof: in a 5-tuple, `{a, b, c}` is a Diophantine triple with card 3 and
  `d > max a (max b c)`, so `d = regularExtension a b c`, and in the Euler
  branch `regularExtension a b c = 4 * r * (a + r) * (b + r)`, contradicting
  `d ≠ 4 * r * (a + r) * (b + r)`.
- Extension uniqueness of a triple is an integral-points statement on the
  elliptic curve `E : y^2 = (a x + 1)(b x + 1)(c x + 1)`. The twins `d±` are
  special points; excluding further integral points needs Baker-Davenport style
  bounds. For `{1, 3, 8}` this is literally the Baker-Davenport theorem, which
  the FC docstring cites (`hasUniqueExtension_of_1_3_8`, itself unproved in the
  pinned library). Nothing of this theory is in Mathlib at the pin.
- The mod-4 / mod-3 density hypotheses cannot close the goal. A residue search
  over `ℤ/48` (all pairwise products + 1 quadratic residues, `r^2 = ab + 1`,
  `c = a + b + 2r`, both divisibility counts) is satisfiable, e.g.
  `(a, b, c, d, e, r) ≡ (0, 0, 2, 0, 0, 1) (mod 48)`. In the Euler branch a
  Diophantine tuple even forces `4 ∣ d` and `4 ∣ e`: only 9 residue pairs
  `(a, b) mod 4` are compatible with `a * b + 1` being a square, and in each of
  them the pair conditions `a*d+1`, `b*d+1`, `c*d+1` (all squares) give
  `d ≡ 0 (mod 4)` -- e.g. `c ≡ 2` forces `d ≡ 0` from `c*d+1` being a square,
  and `a ≡ 2` forces `d ≡ 0` by the mod-8 lemma -- and the same for `e`. So the
  count hypotheses are redundant under the Diophantine assumption and add no
  contradiction.
- In principle `H1` could be easier than the conjecture because it also
  assumes a 5-tuple. But the known resolution of the 5-tuple problem (HTZ19) is
  a very long argument absent from the pinned library, and no short descent was
  found.

## 5. Tactics tried / sweep

- Local Lean is disabled on this host (Windows ARM64), so no tactic transcript
  could be produced. A Stage-1 sweep (`grind`, `aesop`, `omega`, `simp`,
  `norm_num`, `linarith`, `nlinarith`, `ring`, ...) is not meaningful against a
  `∀`-statement whose core is an open conjecture; it can only close arithmetic
  side goals.
- Python side searches (allowed, outside Lean): exhaustive residue search over
  `ℤ/12, ℤ/16, ℤ/24, ℤ/48` for a modular inconsistency (none exists); brute
  force over small Diophantine quadruples `a < b < c < d` (all found are
  regular, `d = d+`); extension search for the Euler triples `{1,3,8}`,
  `{1,8,15}`, `{3,8,21}`, `{1,15,24}`, `{2,4,12}`, `{3,5,16}` (iterating
  `z` with `c ∣ z^2 - 1` and testing `a*d+1`, `b*d+1`), which finds only the
  regular extension `d+` besides the trivial `0`.

## 6. What `attempt.lean` contains

- `euler_ac`, `euler_bc`: `a * c + 1 = (a + r)^2` and `b * c + 1 = (b + r)^2`.
- `regularExtension_euler`: `regularExtension a b c = 4 * r * (a + r) * (b + r)`.
- `regularity_identity`: the identity of section 3, over `ℤ`.
- `solution_of_hasUniqueExtensionOfForall`: `H1` from `∀ a b c, HasUniqueExtension a b c`.
- It contains no `OMA.solution`: the conditional theorem has an extra hypothesis,
  so it is not the target, and no honest unconditional proof exists from the
  pinned library.

## 7. Confidence

- Very high that the full target is not currently provable from the pinned
  library: the reduction to `HasUniqueExtension` is a proof, not a guess, and
  that statement is open. The remaining confidence is about the exact boundary
  (whether the 5-tuple structure makes the Euler case easier than the general
  conjecture); medium there, no route found either way.
- The helper lemmas in `attempt.lean` are elementary but were not
  kernel-checked on this host (no local Lean).

## 8. Remaining goal

`H1` in full. It needs a proof that Euler triples have a unique positive
extension above the maximum (integral points on the associated elliptic
curve), i.e., at least the Euler case of the strong Diophantine 5-tuple
conjecture. Not attempted further.
