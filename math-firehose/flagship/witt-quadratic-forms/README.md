# Witt's extension theorem

Flagship Lean project for target **Q8028529** (Witt's theorem), staged inside `dp1x/frontier`
on branch `feat/math-firehose`.  No standalone GitHub repository is created.

## Statement (as locked in `Challenge.lean`)

For a field `K` with `2 ≠ 0`, a finite-dimensional `K`-vector space `V`, a symmetric
nondegenerate bilinear form `B` on `V`, subspaces `W₁ W₂` and an isometry `f : W₁ ≃ₗ[K] W₂`:

```lean
theorem witt_extension
    {K : Type*} [Field K] [NeZero (2 : K)]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hND : B.Nondegenerate)
    (W₁ W₂ : Submodule K V) (f : W₁ ≃ₗ[K] W₂)
    (hIso : ∀ x y : W₁, B (f x) (f y) = B x y) :
    ∃ g : V ≃ₗ[K] V, (∀ x y : V, B (g x) (g y) = B x y) ∧
      (∀ x : W₁, g x = f x)
```

Read: every isometry between subspaces of a nondegenerate symmetric bilinear space extends to
an isometry of the whole space.  No nondegeneracy hypothesis is imposed on `W₁`/`W₂`: the
statement covers totally isotropic and degenerate subspaces too.

Edge cases audited before locking: `W₁ = ⊥` (then `W₂ = ⊥`, take `g = id`), `W₁ = ⊤` (then
`W₂ = ⊤`, take `g = f`), `W₁` totally isotropic, and `W₁` degenerate with nonzero radical
`W₁ ∩ W₁ᗮ`.

## Proof outline

The workhorse is `Witt.WittStmt B`: for every subspace `U` and every isometric embedding
`F : U → V` (injective on `U`), there is a `B`-isometry `g` of `V` with `g = F` on `U`.  The
challenge statement follows by extending `f` to a linear map `V →ₗ[K] V`.

1. **Reflections** (`Reflection.lean`, `exists_reflection`).  For anisotropic `a`
   (`B a a ≠ 0`) the reflection `y ↦ y - (2 B a y / B a a) • a` is an involutive linear
   equivalence preserving `B`.  It is `Module.reflection` for the linear form
   `(2 / B a a) • B a`.
2. **Equal norms are conjugate** (`Reflection.lean`, `exists_isometry_of_norm`).  If
   `B p p = B q q ≠ 0`, reflect in `p - q` when `B (p-q) (p-q) ≠ 0`; otherwise
   `B (p+q) (p+q) = 4 B p p ≠ 0` and the composition of reflections in `p + q` and in `q`
   sends `p` to `q`.
3. **Radical extension step** (`Hyperbolic.lean`, `witt_extend_step`).  If `U` is degenerate,
   take a radical vector `0 ≠ u ∈ U`, a hyperbolic partner `x` with `B u x = 1`, and correct a
   vector `x₂` with `B x₂ x₂ = B x x` inside the affine line `x₁ + K • F u`.  Then
   `F' = F + (B u).smulRight (x₂ - F x)` extends `F` isometrically and injectively to
   `U' = U ⊔ K • x`.  This replaces every case split on `x - z ∈ H ∩ Hᗮ`.
4. **Nondegenerate source** (`Extension.lean`, `witt_symm_nondeg`).  For `(B.restrict U)`
   nondegenerate, choose anisotropic `u ∈ U`, conjugate `F u` back to `u` (step 2), and recurse
   on `uᗮ` (nondegenerate, smaller dimension) using the projection
   `q v = v - (B u u)⁻¹ B u v • u`; glue the result with the identity on `K • u`.
5. **Double induction** (`Extension.lean`, `witt_aux`).  Strong induction on `finrank K V`
   (outer) and on `finrank K V - finrank K U` (inner).  A degenerate `U` is enlarged by step 3
   (inner measure decreases); a nondegenerate `U` is handled by step 4 (outer measure
   decreases).

The architecture follows the Apache-2.0 licensed Lean development
`AxiomMath/LeanEval-solutions`, file
`cfsg/LeanEval/NikolovSegal/Inputs/APRForms27/FormsWitt.lean` (Witt section), specialized to
symmetric forms in characteristic `≠ 2`.  The final proof is checked by the six-kernel
comparator, not by the provenance of the sketch.

## File / line summary (Lean sources)

| File | Lines | Content |
|---|---:|---|
| `Challenge.lean` | 17 | target statement (the only `sorry`) |
| `Solution.lean` | 1 | imports `Solution.Witt.Main` |
| `Solution/Witt/Basic.lean` | 1 | umbrella `import Mathlib` |
| `Solution/Witt/Reflection.lean` | 85 | reflection isometry, equal-norm transitivity |
| `Solution/Witt/Hyperbolic.lean` | 130 | radical extension step |
| `Solution/Witt/Extension.lean` | 241 | nondegenerate induction, double induction, workhorse |
| `Solution/Witt/Main.lean` | 31 | the root-namespace theorem |

`Solution/` has 5 files and 488 lines; 0 `sorry` and 0 banned tokens
(`math-firehose/lint.py`: `0 violation(s) in 5 file(s) checked`).

Environment note (fact, cause not identified): at this pin, the bare identifier `W` is not
accepted as a binder name inside the root `Witt` namespace (the same binder is accepted in a
nested namespace and outside it).  The one affected binder was renamed `W → X`; no mathematics
changed.

## Pin

- `lean-toolchain`: `leanprover/lean4:v4.36.0`
  (Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- Mathlib `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

## CI / comparator verdict

- Run: <https://github.com/dp1x/frontier/actions/runs/51431000532>
  (`flagship-witt`, commit `30e4b6b`, branch `feat/math-firehose`, success).
- `lake comparator --config comparator.json --paranoid` → exit 0,
  **all six kernels accept**: Lean paranoid, `lean4lean` (26170 declarations), `nanoda`,
  `con-leche` (26169 declarations), `con-ron` (26169 declarations), Lean default.
  Verbatim tail: `Your solution is okay!`
- Axioms of `witt_extension`: `⊆ {propext, Classical.choice, Quot.sound}` (no `sorryAx`).
- Build warnings: 16 in the `lake build` step, all cosmetic or structural:
  4 × module-system notice for the umbrella `import Mathlib`
  (`Challenge.lean` and `Solution/Witt/Basic.lean`, each built twice),
  1 × the intentional `declaration uses sorry` in `Challenge.lean`,
  4 × `push_neg` deprecation,
  1 × `haveI` style hint,
  6 × unused `simp` arguments.

## Reproducing

Local `lake build` is prohibited in this workspace (heavy build trees must not persist
locally).  Run the CI job instead:

```bash
gh workflow run flagship-witt.yml --ref feat/math-firehose -f expect=accept
```

The workflow runs `lake update`, `lake exe cache get`, `lake build` and
`lake comparator --config comparator.json --paranoid` on `ubuntu-latest`, and uploads both logs
as artifacts.

Static banned-token pre-filter (no Lean needed):

```bash
python math-firehose/lint.py $(find math-firehose/flagship/witt-quadratic-forms/Solution -name '*.lean')
```
