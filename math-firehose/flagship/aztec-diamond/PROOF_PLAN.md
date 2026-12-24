# Aztec Diamond (`Q4832965`) — Proof Plan (field of arrows)

**Status: COMPLETE (CI-certified on all six comparator kernels).**
Statement (`Challenge.lean`): `Nat.card (DominoTiling n) = 2^(n(n+1)/2)`
for tilings encoded as fixed-point-free adjacent involutions on `aztecCells n`.

## Step 0 gate (2026-12-24)

- `docs/1000.yaml`: `Q4832965` title-only. Absent from Mathlib.
- PR search `Aztec type:pr` in mathlib4: 0.

## Discarded earlier approach

The earlier domino-shuffling plan (slide, bad/good `2×2` blocks, cell-count
induction, `PartialTiling`) and its Python convention checks were discarded.
The completed proof uses only the Fendler–Grieser field-of-arrows construction.

## Proof plan actually formalized

1. **Locked grid core** (`Solution/AztecDiamond/Grid.lean`):
   root definitions verbatim; cell membership criterion
   `|2x+1| + |2y+1| ≤ 2n`; `TilingSet`/`Domino` canonical encoding if needed;
   `Fintype (DominoTiling n)` by injection into `cells → cells`;
   `Nat.card (DominoTiling 0) = 1`.
2. **Coordinates and cell decomposition** (`Arrows.lean`):
   `swneSq`, `nwseSq`, `interiorNode`; membership in `AD_{n+1}`, inner
   membership in `AD_n`, injectivity, disjointness, and parity-based
   surjectivity (with exact integer half-coordinate formulas).
3. **Arrow fields and counting**:
   six allowed local patterns (`attracting`, `repelling`, four `transient`);
   `OutwardField`/`InwardField`; flipping equivalence; telescoping
   `repellingCount F = attractingCount F + (n+1)` using boundary conditions.
4. **Bijection with decorated fields**:
   four slot cells around each node; `mateSlot` pairing table; `rawPartner`
   reconstruction; forward fields `outS/outT/inS/inT`; `tilingOfOut`/
   `tilingOfIn`; mutual inverses; equivalences
   `DominoTiling (n+1) ≃ Σ F : OutwardField n, (RepellingNode F → Bool)` and
   `DominoTiling n ≃ Σ G : InwardField n, (RepellingNode G → Bool)`.
5. **Recurrence and induction** (`Arrows.lean`, `Main.lean`):
   `card T_{n+1} = ∑_F 2^rep(F) = ∑_F 2^att(F) · 2^(n+1)
   = 2^(n+1) · card T_n`; the exponent identity
   `(n+1) + n(n+1)/2 = (n+1)(n+2)/2`; induction from `card T_0 = 1`.
6. **Root wrapper** (`Solution.lean`): exact `Challenge.lean` signature.

## Verification

- Certified code commit: `43d3202` on `feat/math-firehose`.
- CI run: <https://github.com/dp1x/frontier/actions/runs/51687486595>
  (`ubuntu-latest`, Lean 4.36.0 / Mathlib v4.36.0).
- `lake build`: success (18,260 jobs).
- `lake comparator --config comparator.json --paranoid`: exit 0; Lean
  paranoid, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, Lean default all
  accept; exported constants use only `propext`, `Classical.choice`,
  `Quot.sound`; no `Solution/` sorry or introduced axiom.
- Warning count: 134 lines (2 Challenge + 2 Grid module-system notices, the
  intentional Challenge sorry, and 129 cosmetic Arrows linter warnings).
