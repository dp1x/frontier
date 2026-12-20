# wp-ryser-s-conjecture.R2.H2.R1.H2

**Verdict: stopped -- the target needs the full Ryser conjecture. No proof of the
target is submitted.**

## 1. Target and exact statement form

- Target: the step target `H2` of
  `math-firehose/lean/oma/reductions/wp-ryser-s-conjecture.R2.H2.R1.lean`
  (def at lines 117-129). It is declared as `def H2 : Prop`, not as a theorem.
- Because `H2` is a definition, `type_of% @OMA.R_wp_ryser_s_conjecture_R2_H2_R1.H2`
  is `Prop`, and a literal reading of that template would be vacuous. For step
  targets the OMA guard takes the proposition itself
  (`#oma_guard proof OMA.solution H2`; see `oma-guard/oma_guard.lean` lines
  14-15 and `lean/README.md` lines 9-10). The exact deliverable statement is:

  ```
  theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R2_H2_R1.H2 := by ...
  ```

## 2. Back-translation

`H2` says: for every `r ≥ 3`, every finite `r`-partite `r`-uniform hypergraph `H`
on a finite vertex type `V` (`part : V → Fin r`; every edge has exactly one
vertex in each part) with `r ≤ H.card`, if there is **no** matching `M ⊆ H`
such that

1. `M` meets every edge (`∀ f ∈ H, ∃ e ∈ M, (f ∩ e).Nonempty`), and
2. every `e ∈ M` is `CanShrink H e`, where `CanShrink` means either
   - some `a ∈ e` can be deleted: every other edge through `a` still meets
     `e \ {a}`, or
   - two vertices `a ≠ b` of `e` can be replaced by one vertex `c`: every other
     edge through `a` or `b` contains `c`,

then there are a transversal `T` (`∀ e ∈ H, (e ∩ T).Nonempty`) and a matching
`M ⊆ H` with `T.card ≤ (r - 1) * M.card`.

In combinatorial terms this is exactly Ryser's inequality `τ(H) ≤ (r-1)·ν(H)`
for the residual hypergraphs.

## 3. Why it is not provable now (the key point)

- The repository itself composes this statement into the full conjecture:
  `R2.main : H1 → H2 → type_of% @OMA.S_wp_ryser_s_conjecture.main` and
  `R2.H2.R1.main : H1 → H2 → OMA.R_wp_ryser_s_conjecture_R2.H2`. A proof of this
  `H2` would therefore prove Ryser's conjecture (using the rank-two case, which
  is König's theorem, and the easy `|H| ≤ r - 1` case).
- More directly: let `H` be a counterexample to Ryser with `r ≥ 3` and
  `|H| ≥ r`. If a good `M` as above existed, `cover_from_matching` (lines 84-107
  of the same file) would produce `T` and `M` with `|T| ≤ (r-1)·|M|`,
  contradicting that `H` is a counterexample. Hence every counterexample
  satisfies the hypothesis `¬ ∃ M ...` of `H2`: `H2` is exactly the assertion
  that no counterexample exists in the residual case.
- Ryser's conjecture is open for `r ≥ 4`. From the Wikipedia article
  `Ryser's conjecture` (fetched 2026-12-20): it is listed as an unsolved
  problem; `r = 3` was proved by Aharoni; the case `ν = 1` for `r = 4, 5` was
  proved by Tuza; a weaker bound `τ ≤ (r-ε)·ν` for `r = 4, 5` is due to
  Haxell and Scott. For `r = 3` alone the statement is Aharoni's theorem, whose
  proof uses the Aharoni-Haxell theorem and is not in Mathlib at the pin.
- Conclusion: the full target cannot be attempted successfully now; per the
  instructions I stopped. Any proof would have to be a proof of Ryser's
  conjecture for `r ≥ 4` (and of Aharoni's theorem for `r = 3`), not a
  formalization exercise.

## 4. Combinatorics used

- Matching / transversal duality; a maximal matching meets every edge; the
  trivial bound `τ ≤ r·ν` from the union of a maximal matching.
- The whole content is saving one vertex per matching edge: local covers of all
  edges meeting `e` by `e` minus one vertex (size `r-1`), glued over a matching
  that meets everything (`cover_from_matching`).
- Hall-type theorems for hypergraphs (Aharoni-Haxell) are the known route for
  `r = 3`; they are not in Mathlib at the pin.

## 5. Tactics tried / sweep

- A Stage 1 tactic sweep is not meaningful against an open `∀ r` statement, and
  this host has no local Lean (CI only), so no tactic transcript could be
  produced. The usual sweep (`grind`, `aesop`, `omega`, `simp`, `linarith`, ...)
  would only close arithmetic side goals, never the combinatorial core.
- Premise sweep via Loogle was done for the Finset API used by the partial
  proof: `Finset.card_biUnion_le_card_mul`
  (Mathlib.Algebra.Order.BigOperators.Group.Finset), `Finset.mem_biUnion`
  (Mathlib.Data.Finset.Union), `Finset.card_pos` and `Finset.card_singleton`
  (Mathlib.Data.Finset.Card), `Finset.mem_filter`
  (Mathlib.Data.Finset.Filter).

## 6. What `attempt.lean` contains

- `OMA.wp_ryser_h2_attempt.matching_case`: the branch where `H` is already a
  matching. With `M = H` and `T` = the vertices of one fixed part `i` (at most
  one per edge by uniformity), every edge meets `T`, and
  `|T| ≤ |H|·(r-1) = (r-1)·|M|` by `Finset.card_biUnion_le_card_mul`.
  Fully proved with elementary Finset steps.
- This branch is easy and is in fact excluded by the residual hypothesis (for a
  matching `H`, `M = H` is trivially shrinkable), so it illustrates the covering
  mechanism but is **not** progress on the open residual case.

## 7. Confidence

- Very high that the full target is equivalent to Ryser and hence currently
  unprovable: the reduction argument of section 3 is a proof, not a guess.
- The partial `matching_case` proof is elementary; high confidence, but it is
  not kernel-checked (no local Lean on this host).

## 8. Remaining goal

`H2` in full. It needs Ryser's conjecture for `r ≥ 4` (open) and Aharoni's
theorem for `r = 3` (deep, absent from Mathlib). Not attempted further.
