# Aztec Diamond (`Q4832965`) — Proof Plan (domino shuffling)

**Statement** (`Challenge.lean`, audited): `Nat.card (DominoTiling n) = 2^(n(n+1)/2)`
for tilings encoded as fixed-point-free adjacent involutions on `aztecCells n`.
Pure finite combinatorics — Elkies–Kuperberg–Larsen–Propp shuffling, no
Kasteleyn/Pfaffian/determinants.

## Step 0 gate (2026-12-24)
- `docs/1000.yaml`: `Q4832965` title-only. ✓ absent
- PR search `Aztec type:pr` in mathlib4: 0. ✓

## Python verification (DONE, `R:\firehose\aztec_check2.py`, brute force n=0..3)
Counts `1, 2, 8, 64` ✓; `|cells n| = 2n(n+1)` ✓. Verified conventions:
- `isWhite n (x,y) := (x+y+n) % 2 = 1`. Horizontal domino (min corner `(x,y)`):
  white→`N` slide `(0,+1)`, else `S` slide `(0,−1)`. Vertical: white→`E` `(+1,0)`,
  else `W` `(−1,0)`.
- **Bad blocks** in `AD_n`: `sq(i,j) ⊆ aztecCells n`, `isWhite n (i,j)`, tiled by
  horizontal colliding pair (`N` bottom, `S` top) or vertical pair (`E` left, `W` right).
- **Good blocks** in `AD_{n−1}`: `sq(i,j) ⊆ aztecCells (n−1)`, **`isWhite n (i,j)`**
  ← *same parity as the larger diamond* (the blueprint's open question; the naive
  guess `isWhite (n−1)` FAILS at n=3: uncovered `sq(−1,−1)` has
  `(−1−1+2)%2 = 0`). Verified: with `isWhite n` parity everything passes.
- Forward: deleting bad blocks + sliding survivors gives pairwise-disjoint
  dominoes inside `AD_{n−1}`; uncovered cells partition into good blocks;
  `|bad| − |good| = n`; fibers exactly `2^|bad|` (resp. `2^|good|` from below).
- Inverse slide is *uniquely* determined: a partial-tiling domino `D` has exactly
  one shift `v ∈ {(0,±1),(±1,0)}` with `orient_n(D−v)` sliding by `v`
  (consistency search, unique in all n≤3 cases) — formalizable by `omega` case split.

## Lean architecture (TODO)
1. `Grid.lean`: `|aztecCells n| = 2n(n+1)` (induction / Finset card computation);
   `DominoTiling n` finite (injection `partner ↾ cells` into `cells → cells`);
   `aztecCells 0 = ∅`, `Nat.card (DominoTiling 0) = 1`.
2. `Shuffle.lean`: orientation/slide/bad/good definitions; local lemmas by
   coordinate case analysis + `omega`: slid survivors disjoint & inside;
   uncovered = disjoint good blocks (local 2×2 parity argument, Propp §2);
   inverse-slide uniqueness; fiber counts `2^|bad|`, `2^|good|` via
   `Finset.card` of choices per block (independent H/V per block: product type).
3. `Main.lean`: recurrence
   `card T_{m+1} = ∑_P 2^|bad P| = 2^(m+1) · card T_m` (cell count forces
   `|bad| = |good| + (m+1)`), induction ⇒ `2^(n(n+1)/2)`.

## Status
Conventions machine-verified in Python; Lean formalization not yet written.
Workflow in `reject-sorry` mode until complete. Scratch: `R:\firehose\aztec_check*.py`
(transient, delete after session or keep ≤256 MiB — currently tiny).
