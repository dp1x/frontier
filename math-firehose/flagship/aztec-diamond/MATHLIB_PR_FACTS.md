# Mathlib upstream facts — Aztec Diamond (`Q4832965`)

**Facts only. This is not PR text.** A human must write any Mathlib PR,
review, or Zulip prose and make any attribution or placement decision.

Collected 2026-12-24 via `gh api` / `curl` (no web search tool).

## Target and absence

- `Q4832965` in `leanprover-community/mathlib4` `docs/1000.yaml` has the title
  `Aztec diamond theorem` only; it has no `decl`, `decls`, or `url` field.
- Mathlib PR search `Aztec type:pr`: 0 open PRs (checked 2026-12-24).
- No domino-tiling or Aztec-diamond API was found in Mathlib at this pin; the
  challenge statement is self-contained finite combinatorics.

## Formal declaration

The locked statement is in `Challenge.lean`:

```lean
theorem aztec_diamond_count (n : ℕ) :
    Nat.card (DominoTiling n) = 2 ^ (n * (n + 1) / 2)
```

with cells `aztecCells n`, grid adjacency `isGridAdj`, and tilings encoded as
fixed-point-free adjacent involutions `DominoTiling n`.

## Proof reference used

- Manuel Fendler and Daniel Grieser, *A new simple proof of the Aztec diamond
  theorem*, arXiv:1410.5590v1 (published 2014-10-21, math.CO, 6 pages;
  metadata checked via the arXiv API). The project brief cites the journal
  version as *Graphs & Combinatorics* (2016).
- Proof method: the "field of arrows" construction, the six allowed local
  arrow patterns around an interior node, the inner/outer arrow fields, and
  the flip identity counting repelling and attracting nodes. No Kasteleyn,
  Pfaffian, or determinant machinery is used.
- Historical statements: Elkies–Kuperberg–Larsen–Propp (1992) proved the
  original theorem; Propp's domino shuffling and Kuo condensation are
  alternative expositions. No upstream PR prose was copied.

## CI facts

- The proof source was certified at commit `43d3202` by
  <https://github.com/dp1x/frontier/actions/runs/51687486595>.
- `lake build` succeeded (18,260 jobs).
- The paranoid comparator accepted the solution on Lean paranoid,
  `lean4lean`, `nanoda`, `con-leche`, `con-ron`, and Lean default.
- The comparator export listed only permitted axioms `propext`,
  `Classical.choice`, and `Quot.sound`; no `sorry` or introduced axiom.
- `lean4lean` checked 9,171 declarations; `con-leche` and `con-ron` each
  accepted 9,170 declarations (`--verified`).
- The build/comparator log has 134 warning lines: module-system notices for
  Challenge and Grid, the intentional `Challenge.lean` sorry, and cosmetic
  linter warnings in `Arrows.lean`; no `Solution/` sorry or introduced axiom.
- The certification was CI-only; no local Lake build is evidence for this
  record.
