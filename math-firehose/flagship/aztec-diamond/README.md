# Aztec diamond theorem (`Q4832965`)

Flagship Lean project for the Aztec diamond theorem: the number of domino
tilings of the order-`n` Aztec diamond is `2^(n(n+1)/2)`. The proof is
CI-certified on branch `feat/math-firehose`.

## Statement

For every `n : ℕ`, with `aztecCells n` the finite set of lattice squares
`p = (x, y)` satisfying `|2x + 1| + |2y + 1| ≤ 2n`, and `DominoTiling n` the
fixed-point-free adjacent involutions on `aztecCells n`,

```lean
theorem aztec_diamond_count (n : ℕ) :
    Nat.card (DominoTiling n) = 2 ^ (n * (n + 1) / 2)
```

The locked declaration is in `Challenge.lean`. The root-namespace wrapper in
`Solution.lean` matches that declaration; the namespaced proof theorem is
`AztecDiamond.aztec_diamond_count` in `Solution/AztecDiamond/Main.lean`.

## Proof architecture (field of arrows)

The proof follows Manuel Fendler and Daniel Grieser, *A new simple proof of the
Aztec diamond theorem*, arXiv:1410.5590v1 (2014), with all lattice coordinates
formalized directly over `ℤ × ℤ`.

- `Solution/AztecDiamond/Grid.lean`: the locked root definitions
  (`aztecCells`, `isGridAdj`, `DominoTiling`) verbatim, membership and
  finiteness lemmas, the canonical tiling equivalence, the `Fintype` instance
  via injection into functions on cells, and the base count
  `Nat.card (DominoTiling 0) = 1`.
- `Solution/AztecDiamond/Arrows.lean`:
  - exact `SW--NE` and `NW--SE` cell families `swneSq`, `nwseSq` and interior
    nodes `interiorNode`; membership in `AD_{n+1}`, inner membership in `AD_n`,
    injectivity, disjointness, and parity-based surjectivity onto `AD_{n+1}`;
  - `OutwardField` and `InwardField` with the six allowed local arrow patterns
    (`attracting`, `repelling`, four `transient` patterns), boundary conditions,
    the `flipEquiv : OutwardField n ≃ InwardField n`, and the telescoping
    identity `repellingCount = attractingCount + (n + 1)`;
  - slot cells around a node, the local pairing table `mateSlot`, the
    decorated-field partner reconstruction `rawPartner`, backward maps
    `tilingOfOut` / `tilingOfIn`, forward maps `outS/outT` and `inS/inT`,
    mutual inverse lemmas, and the two bijections
    `DominoTiling (n+1) ≃ Σ F : OutwardField n, (RepellingNode F → Bool)` and
    `DominoTiling n ≃ Σ G : InwardField n, (RepellingNode G → Bool)`;
  - the recurrence `Nat.card (DominoTiling (n+1)) = 2^(n+1) * Nat.card
    (DominoTiling n)` via the flip and the exponent identity.
- `Solution/AztecDiamond/Main.lean`: induction on `n` proving
  `AztecDiamond.aztec_diamond_count` from `card_dominoTiling_zero` and the
  recurrence.
- `Solution.lean`: root-namespace wrapper for the locked challenge theorem.

No lemma in `Solution/` uses `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `partial`, `implemented_by`, `extern`, or `decide := true`.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/51687486595> certifies
commit `43d3202` with:

- `lake build` successful (18,260 jobs);
- `lake comparator --config comparator.json --paranoid` successful;
- all six kernels accepting: Lean paranoid, `lean4lean` (9,171 declarations),
  `nanoda`, `con-leche` (9,170 declarations, `--verified`), `con-ron`
  (9,170 declarations, `--verified`), and Lean default;
- exported constants containing only the permitted axioms `propext`,
  `Classical.choice`, and `Quot.sound`; no `sorry` or introduced axiom;
- 134 warning lines in the build log: module-system import notices (Challenge
  and Grid), the intentional `Challenge.lean` sorry, and cosmetic linter
  warnings in `Arrows.lean` (unreachable/unused tactic lints, deprecated
  lemma names, unused simp arguments, and unused variable names); no
  `Solution/` sorry or introduced axiom.

## Reproducing

Local Lake compilation is intentionally not run in this workspace. Use CI:

```bash
gh workflow run flagship-aztec-diamond.yml --ref feat/math-firehose -f expect=accept
```

The workflow resolves dependencies, downloads the Mathlib cache, builds the
project, and runs the paranoid comparator. It uploads both build and
comparator logs.

## References

- Manuel Fendler and Daniel Grieser, *A new simple proof of the Aztec diamond
  theorem*, arXiv:1410.5590v1 (2014).
- Noor Elkies, Greg Kuperberg, Michael Larsen, and James Propp, *Alternating
  sign matrices and domino tilings* (1992), original theorem statement.
