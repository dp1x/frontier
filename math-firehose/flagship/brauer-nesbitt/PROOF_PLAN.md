# Brauer–Nesbitt (`Q4958227`) — Proof Plan

**Statement** (`Challenge.lean`, audited): for any field `k`, finite-dim `k`-algebra
`A`, finite-dim `A`-modules `M, N` (scalar towers), if
`charpoly (lsmul a on M) = charpoly (lsmul a on N)` for all `a ∈ A`, then `M, N`
have composition series of equal length with pairwise `A`-isomorphic factors after
a permutation. No Brauer characters, no char-0 hypothesis — works in char `p` too.
`bnFactor` is defined in both `Challenge.lean` and `Solution/…/Main.lean`
(flagship pattern: Solution never imports Challenge).

## Step 0 gate (2026-12-24)
- `docs/1000.yaml`: `Q4958227` title-only. ✓ absent
- PR search `Brauer Nesbitt type:pr` in mathlib4: 0. ✓
- Mathlib API confirmed via loogle: `CompositionSeries` (Jordan–Hölder),
  `Algebra.lsmul : A →ₐ[R] (M →ₗ[R] M)` (needs `SMulCommClass A k M` instance — CI check).

## Architecture

1. **`Filtration.lean` — TODO.**
   - `exists_compositionSeries`: induction on `finrank k M`; minimal nonzero
     `A`-submodule is simple; recurse on quotient (or use Mathlib existence for
     `JordanHolderLattice (Submodule A M)` under Artinian hypothesis).
   - `charpoly_shortExact`: basis of `U` extended to `M`
     (`Submodule.exists_isCompl` / basis extension); matrix of `lsmul a` is block
     upper-triangular; `Matrix.det_fromBlocks_zero₁₂` ⇒
     `charpoly M a = charpoly U a * charpoly (M ⧸ U) a`.
   - Induction ⇒ `charpoly (lsmul a on M) = ∏ i, charpoly (lsmul a on factor i)`.

2. **`IdempotentLift.lean` — TODO (characteristic-free, ~30 lines).**
   Given ideal `J` with `J^N = 0` and `x² − x ∈ J`, set
   `e = ∑ j ∈ [N, 2N), C(2N−1, j) x^j (1−x)^(2N−1−j)` (work in `Polynomial ℤ`,
   evaluate at `x`). Binomial identity `u + v = (X + (1−X))^(2N−1) = 1` with
   `X^N ∣ u`, `(1−X)^N ∣ v` gives `e(1−e) ∈ J^N = 0`, i.e. `e² = e`; and
   `e ≡ x (mod J)`. No division anywhere.

3. **`Semisimple.lean` — TODO.**
   - `A` finite-dim ⇒ Artinian ⇒ Jacobson radical `J` nilpotent (chain
     `J ⊇ J² ⊇ …` stabilizes; Nakayama ⇒ `J^N = 0`). Check Mathlib:
     `IsArtinianRing`, `Ring.jacobson` nilpotency lemmas (search: 14 hits).
   - `A ⧸ J` semisimple Artinian; Artin–Wedderburn:
     `IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing` (3 hits) ⇒
     `A ⧸ J ≅ ∏ b, Matrix (Fin (d b)) (Fin (d b)) (D b)`.
   - Lift block central idempotents `π_b` to idempotents `e_b ∈ A` (§2).
     Each simple `A`-module lies in exactly one block (`∑ π_b = 1`, simplicity);
     two simples in the same block are `A`-isomorphic (standard simple of block).

4. **`Main.lean` — kill shot.**
   For block `b` with standard simple `S_b`, `d_b = finrank k S_b > 0`:
   `charpoly (e_b on M) = (X−1)^(mult_M(b)·d_b) · X^r` by §1, since `e_b` acts as
   `id` on block-`b` simples and `0` elsewhere. `Polynomial.rootMultiplicity 1`
   (valid since `1 ≠ 0` in any field) ⇒ `mult_M(b) = mult_N(b)` for all `b`.
   Match indices fiberwise (`Fintype.equivOfCardEq` per block) ⇒ `hLen`, `σ`.
   Corollaries (later): `brauer_nesbitt_trace` under `[CharZero k]`;
   group-algebra trace form for `A = MonoidAlgebra k G`.

## Status
Statement audited/scaffolded; proof modules not yet formalized (see README).
Workflow in `reject-sorry` mode until complete.
