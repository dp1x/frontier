# DiophantineTuple.noIntegralDiophantineFiveTuple.R1.H2.R1.H3

**Verdict: stopped -- the target is a special case of the (HTZ) five-tuple theorem /
Fujita's theorem that every quintuple contains a regular quadruple. No proof of
`H3` is submitted.** `attempt.lean` contains only fully proved reduction lemmas.

## 1. Target and exact statement form

- Target: the step target `H3` of
  `math-firehose/lean/oma/reductions/DiophantineTuple.noIntegralDiophantineFiveTuple.R1.H2.R1.lean`
  (def at lines 399-409). It is declared as `def H3 : Prop`, not as a theorem.
- Because `H3` is a definition, `type_of% @OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1.H3`
  is `Prop`, so a literal reading of the template would be vacuous. For step
  targets the OMA guard takes the proposition itself
  (`#oma_guard proof OMA.solution H3`; see `oma-guard/oma_guard.lean` lines
  14-15 and `lean/README.md` lines 9-10). The exact deliverable statement is:

  ```
  theorem OMA.solution : OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1.H3 := by ...
  ```

## 2. Back-translation

Unfolding `IsIntegralDiophantineTuple` (`DiophantineTuple.IsDiophantineTuple` at the
pin: every element is nonzero, and `x * y + 1` is a square for all distinct
elements `x, y`), `H3` says:

> Let `a, b, c, d, e, r, s, t, z, d_minus` be natural numbers with
> `0 < a`, `a < b`, `3 ≤ b`, `2 ≤ r`, `0 < z`,
> `ab + 1 = r^2`, `ac + 1 = s^2`, `bc + 1 = t^2`, `cd + 1 = z^2`,
> `a + b + 2r < c`,
> `a + b + c + 2abc + 2rst < d` (i.e. `d` exceeds the Euler regular extension `d+`),
> `c + d + 2z ≤ e`,
> `0 < d_minus`, `d_minus < c`, and `{d_minus, a, b, c}` is an integral
> Diophantine tuple,
> and at least 3 of `{a, b, c, d, e}` are divisible by 4 and at least 3 by 3.
> Then `{a, b, c, d, e}` is not an integral Diophantine tuple.

The hypotheses force `a < b < c < d < e` (`c < d` from `d+ < d` since `c ≤ d+`;
`d < e` from `c + d + 2z ≤ e`), so this is a Diophantine quintuple with `d` larger
than the regular extension of its three smallest elements. The twin `d_minus`
is the other Euler root `d_ = a + b + c + 2abc - 2rst`, which satisfies
`d_ * d+ = (c - a - b - 2r)(c - a - b + 2r)` (that identity is
`regular_twin_props` in the source file).

## 3. Arithmetic analysis (where the descent stops)

Assume `{a, b, c, d, e}` is integral. Then `{a, b, c, d}` is a quadruple, so
`ad + 1` and `bd + 1` are squares as well, and `d` and `d_minus` are two
extensions of the triple `{a, b, c}`. The natural closing argument is:

1. Euler's extension identity: every extension `d` of `{a, b, c}` satisfies
   `(d - (a + b + c + 2abc))^2 = 4(rst)^2`, i.e. `d = d+` or `d = d_`.
2. Since `d_ < c < d`, this forces `d = d+`, contradicting `d+ < d`.

Step 1 is the obstruction. It is **not** a consequence of the pairwise square
conditions. In Dujella's survey it is Conjecture 2.1 (the strong Diophantine
quintuple conjecture): if `{a, b, c, d}` is a quadruple and `d > max{a, b, c}`
then `d = d+`. The survey lists it as still open
(https://web.math.pmf.unizg.hr/~duje/quint.html, fetched 2026-12-20); it has only
been verified for specific triples (Baker-Davenport for `{1, 3, 8}`, Veluppillai
for `{2, 4, 12}`, Kedlaya for several more, Dujella-Petho, Fujita).

What is known and would close the target:

- Fujita [172] (see the survey): every Diophantine quintuple contains a
  regular quadruple, i.e. for `a < b < c < d < e` in a quintuple, `d = d+`
  (regular extension of `{a, b, c}`). This directly contradicts the
  `d+ < d` hypothesis of `H3`.
- He-Togbe-Ziegler (2019): there is no integral Diophantine quintuple at all.

Neither theorem is available at the pin. The cached `formal-conjectures`
`DiophantineTuple.lean` states only the strong extension conjecture
(`hasUniqueExtension_of_forall`, marked open) and `noIntegralDiophantineFiveTuple`,
both closed by `sorry`; Fujita's quintuple regularity theorem is not stated
there. Citing a `sorry`-closed declaration would inject `sorryAx` and fail the
axiom gate.

Numerical sanity check (local Python, no Lean): searching all triples with
`a < 40`, `b < 60`, `c < 150` for extensions `d > c` up to `2 * 10^7` finds only
the Euler pair `d_-, d+`; in particular no counterexample to Conjecture 2.1
appears in that range, consistent with the survey's remark that all 207
quadruples with maximum below `10^6` are regular. This is evidence, not proof.

## 4. What `attempt.lean` proves

- `OMA.five_subset_four`: a 5-tuple restricts to a 4-tuple on a subset
  (proved directly from the definition, no library lemma needed).
- `OMA.not_large_of_euler_identity`: from
  `a + b + c + 2abc + 2rst < d` and `(d - (a + b + c + 2abc))^2 = 4(rst)^2`
  we get `False`. This is the arithmetic core of step 2 above, done by casting
  to `Int` with `Nat.cast_sub` and closing with `nlinarith`.
- `OMA.h3_of_euler_identity`: a complete reduction
  `(Euler extension identity for all quadruples) → H3`. It extracts
  `IsSquare (ad + 1)`, `IsSquare (bd + 1)`, `IsSquare (cd + 1)` from the assumed
  5-tuple and applies the identity.

The Euler extension identity itself is exactly the missing classical input; it
is not assumed anywhere as proved.

## 5. Tactics tried / Stage 1 sweep

- No local Lean on this host (Windows ARM64), so no tactic transcript exists and
  no CI run was triggered (forbidden for this assignment). The Stage 1 sweep
  (`grind`, `aesop`, `omega`, `simp`, `norm_num`, `simp_all`, `linarith`,
  `nlinarith`, `ring`, `positivity`, `tauto`) cannot apply to an unproven open
  conjecture: after `intro`, the goal is `False` from a 5-tuple assumption plus
  square relations, and no deterministic tactic has the missing theorem in
  context.
- `omega`/`linarith` only handle the order side goals (`b < c`, `c < d`), which
  is what the reduction lemmas do.
- `nlinarith` closes the core arithmetic step once the Euler identity is
  supplied (see `not_large_of_euler_identity`), but cannot produce the identity.
- Premise search (Loogle) was used to confirm `Nat.cast_sub`
  (`Mathlib.Data.Int.Cast.Basic`) and `mul_pos`
  (`Mathlib.Algebra.Order.GroupWithZero.Basic`).

## 6. Confidence

- Very high that the target is true: it follows from Fujita's theorem, and also
  from the He-Togbe-Ziegler theorem.
- Very high that the Euler identity is not derivable from the hypotheses: it is
  Conjecture 2.1 of Dujella's survey, still open.
- High for the mathematics of the reduction lemmas; moderate for
  kernel-acceptance of `attempt.lean`, which could not be compiled locally.

## 7. Remaining goal

`H3` in full. A complete proof needs Fujita's regularity theorem for quintuples
(or the full HTZ theorem) to be formalized first; the `d+ < d` hypothesis then
contradicts `d = d+`. Not attempted further.
