# Frobenius classification of real division algebras

Flagship Lean project for target **Q1361031** (Frobenius theorem on real
division algebras), staged inside `dp1x/frontier` on branch `feat/math-firehose`.
No standalone GitHub repository is created.

## Statement

Every finite-dimensional associative division algebra over `ℝ` is isomorphic
(as an `ℝ`-algebra) to `ℝ`, `ℂ`, or `ℍ = Quaternion ℝ`.

```lean
theorem frobenius_real_division_algebra
    (D : Type*) [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D] :
    Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨
      Nonempty (D ≃ₐ[ℝ] Quaternion ℝ)
```

## Proof outline

The proof is elementary and avoids the trace-form/Cayley–Hamilton route:

1. **Every element has degree ≤ 2 over `ℝ`.** For `a : D`,
   `AdjoinRoot (minpoly ℝ a)` is a finite algebraic extension of `ℝ`.
   Since `ℂ` is algebraically closed with `[ℂ : ℝ] = 2`, every finite
   algebraic extension of `ℝ` embeds in `ℂ`, so
   `(minpoly ℝ a).natDegree ≤ 2`.
2. **Real or quadratic.** Hence `a` is a real scalar, or satisfies
   `a * a = p • a - q • 1` with `p ^ 2 < 4 * q`.
3. **Square roots of `-1`.** The quadratic case is completed to a square:
   `(a - (p/2))² = -r²` with `r² = q - p²/4`; scaling gives `j * j = -1`.
4. **Eigenspace decomposition.** For `j * j = -1`, conjugation by `j` is an
   involution, so `D = Dpos j ⊕ Dneg j` (`IsCompl`), where `Dpos` is the
   `+1`-eigenspace and `Dneg` the `-1`-eigenspace.
5. **The `+1`-eigenspace is a copy of `ℂ`.** `Dpos j = span {1, j}`.
6. **The `-1`-eigenspace is at most two-dimensional over `ℝ`.** For
   `x ∈ Dneg j`, `x ≠ 0`, one has `x * x = -q • 1` with `q > 0`; normalizing
   gives `e₁ * e₁ = -1`, and `Dneg j = span {e₁, j * e₁}`.
7. **Case split.** No `j` with `j * j = -1` forces every element to be a real
   scalar, so `D ≅ ℝ`. With such a `j`: `Dneg j = ⊥` gives `D ≅ ℂ`, and
   `Dneg j ≠ ⊥` gives the quaternion basis `(i, j, k) = (e₁, j, e₁ * j)` and
   `D ≅ ℍ`.

## File / line summary (Lean sources)

| File | Lines | Content |
|---|---:|---|
| `Challenge.lean` | 9 | target statement (the only `sorry`) |
| `Solution.lean` | 1 | imports `Solution.Frobenius.Main` |
| `Solution/Frobenius/Basic.lean` | 15 | module overview docstring |
| `Solution/Frobenius/Quadratic.lean` | 111 | `minpoly_natDegree_le_two`, `real_or_quadratic` |
| `Solution/Frobenius/Trace.lean` | 114 | `Dneg`, `Dpos`, conjugation `conjBy`, `IsCompl` |
| `Solution/Frobenius/Geometry.lean` | 183 | spans, negative squares, normalization, dimension ≤ 2 |
| `Solution/Frobenius/Classification.lean` | 107 | the three algebra-equivalence cases |
| `Solution/Frobenius/Main.lean` | 9 | assembles `frobenius_real_division_algebra` |

## Pin

- `lean-toolchain`: `leanprover/lean4:v4.36.0`
  (Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`).
- Mathlib `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

## CI / comparator verdict

- Run: <https://github.com/dp1x/frontier/actions/runs/51051090349>
  (`flagship-verify`, commit `a36d5aa`, branch `feat/math-firehose`, success).
- `lake comparator --config comparator.json --paranoid` → exit 0,
  **all six kernels accept**: Lean paranoid, `lean4lean`
  (52705 declarations), `nanoda`, `con-leche` (52704 declarations),
  `con-ron` (52704 declarations), Lean default. Verbatim tail:
  `Your solution is okay!`
- Axioms of `frobenius_real_division_algebra`:
  `⊆ {propext, Classical.choice, Quot.sound}` (comparator export list;
  no `sorryAx`).
- Build warnings after polish: 5, all structural and unavoidable:
  4 × module-system notice for the umbrella `import Mathlib` (twice each for
  `Challenge.lean` and `Solution/Frobenius/Basic.lean`, which are built in two
  passes) and 1 × the intentional `declaration uses sorry` in `Challenge.lean`.

## Reproducing

Local `lake build` is prohibited in this workspace (heavy build trees must not
persist locally). Run the CI job instead:

```bash
gh workflow run flagship-verify.yml --ref feat/math-firehose -f expect=accept
```

A local `sorry`/banned-token pre-filter (no Lean needed) is:

```bash
python math-firehose/lint.py $(find math-firehose/flagship/frobenius-real-division/Solution -name '*.lean')
```
