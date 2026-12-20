# Counterexample to `Erdos207.erdos_207.R1.H2` (Phase 12 analysis)

Status: **informal counterexample verified by script** (`fano_check.py`), not a
Lean artifact. The step hypothesis as stated is false, so the reduction
`Erdos207.erdos_207.R1` is unsound (its `main` would be proving the target
from a false hypothesis; the target itself is not judged here).

## Statement

```lean
def H2 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ᶠ n : ℕ in Filter.atTop, n % 6 = 1 ∨ n % 6 = 3 →
    ∀ H : Finset (Finset (Fin n)), H.IsBlockDesign 2 3 → ∀ E ⊆ H,
      2 ≤ E.card → E.card ≤ g → E.card + 3 ≤ (E.biUnion id).card
```

`H.IsBlockDesign 2 3` is the Steiner triple system condition: 3-element
blocks, every pair of points in exactly one block.

## Counterexample

Points `Fin n` with `n = 2^d - 1`, blocks = the lines of `PG(d, 2)` (points are
the nonzero vectors of `F_2^d`, a line is `{a, b, a + b}`).

* This is a Steiner triple system: every pair lies on exactly one line.
* `n = 2^d - 1 ≡ 1 or 3 (mod 6)` for every `d ≥ 2`, so the filter premise holds.
* The Fano plane `PG(2, 2)` embeds as a 3-dimensional subspace of every
  `PG(d, 2)`, `d ≥ 3`.
* In the Fano plane, **4 lines already cover all 7 points**: `E.card = 4`,
  `(E.biUnion id).card = 7`, but `4 + 3 = 7` is not `≤ 7`... precisely, take
  4 lines through a triangle, e.g. `{123, 145, 246, 356}`: union `{1..6}` has
  6 points and `4 + 3 = 7 > 6`.
* Hence for every `g ≥ 4` and every `d ≥ 3` the statement fails at `n = 2^d-1`.
  Since `n` is unbounded, `∀ᶠ n` is false.

`fano_check.py` verifies the STS property up to `PG(4, 2)` and the 4-line
violation. This is the kind of "disguised" defect the per-target live gate
cannot catch: the target itself is fine, the decomposition is not.

## What a Lean disproof would need

A formal `OMA.disproof` of `H2` has to exhibit infinitely many counterexamples.
The finite part (Fano STS + 4 lines) is decidable; the infinite family needs
`PG(d, 2)` for all `d`, i.e. Mathlib's projective geometry over `ZMod 2` plus
the STS bookkeeping. That is a serious formalization, not a 4-round task.
