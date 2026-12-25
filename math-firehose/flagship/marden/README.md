# Marden's theorem (`Q1568612`, 1945) — Steiner inellipse foci

Flagship Lean project for Marden's theorem: for every non-collinear triangle
`(z₁, z₂, z₃)` in `ℂ`, the two roots of the derivative of
`p(z) = (z - z₁)(z - z₂)(z - z₃)` are the foci of the Steiner inellipse.

```lean
theorem marden_theorem (z₁ z₂ z₃ : ℂ)
    (hNonCol : ((z₂ - z₁) * star (z₃ - z₁)).im ≠ 0) :
    ∃ f₁ f₂ : ℂ,
      let p : Polynomial ℂ :=
        (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) *
        (Polynomial.X - Polynomial.C z₃)
      p.derivative = Polynomial.C (3 : ℂ) *
        (Polynomial.X - Polynomial.C f₁) * (Polynomial.X - Polynomial.C f₂) ∧
      IsSteinerInellipseFoci z₁ z₂ z₃ f₁ f₂
```

`IsSteinerInellipseFoci` states that there is `c > ‖f₁ - f₂‖` such that the
ellipse `{w : ℂ | ‖w - f₁‖ + ‖w - f₂‖ = c}` passes through the three side
midpoints, and every other point on each of the three side lines lies strictly
outside the ellipse.

## Proof architecture

All Solution modules are below 300 lines:

- `Solution/Marden/Basic.lean` (218 lines): the locked
  `IsSteinerInellipseFoci` definition replicated in the solution module; cyclic
  non-degeneracy of triangle area; derivative formula
  `p' = 3 X² - 2(a+b+c) X + (ab+bc+ca)`; Vieta data for the two critical
  points; exact quadratic factorization `p' = 3 (X-f₁)(X-f₂)`; midpoint
  product/sum identities; parallelogram-law norm identity; proof that the three
  midpoint distance sums are equal.
- `Solution/Marden/Tangent.lean` (194 lines): the focus-off-side-line
  imaginary-part lemma, a conjugation partner for the normalized focus vectors
  `u, v` with `u v = -1/12`, the non-collinearity (`SameRay`) lemma,
  strict triangle inequality after normalizing by the side vector
  `b-a`, and the resulting strict tangent-side inequality for one side.
- `Solution/Marden/Main.lean` (167 lines): converts the hypothesis
  `((z₂-z₁) * star (z₃-z₁)).im ≠ 0` into the ordered side condition; proves
  the focal length is strictly smaller than the midpoint distance sum via the
  exact norm identity
  `(‖u‖+‖v‖)² - ‖u-v‖² = 2(‖u‖‖v‖ + Re(u conj v)) > 0`
  using `conj v = -k u` and `u.im ≠ 0`; assembles the derivative factorization
  and all six conditions of `IsSteinerInellipseFoci` for the three sides.
- `Solution.lean`: root wrapper matching the locked `Challenge.lean` name.

No lemma in `Solution/` uses `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `partial`, `implemented_by`, `extern`, or `decide := true`.

Proof structure for the cyclic/complex-norm lemmas was adapted from the public
Atlas-Lean / MathProof formalization (disclosed in `MATHLIB_PR_FACTS.md`);
the Challenge statement's derivative factorization and strict focal-length
condition are verified in addition here.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/51787043385> certifies
commit `ba267f9d0a8b3b256707513f786eb6917856e1ae` on `feat/math-firehose`:

- `lake build` successful (18257 jobs);
- `lake comparator --config comparator.json --paranoid` exit 0;
- all six kernels accept: Lean paranoid, `lean4lean` (48,158 declarations),
  `nanoda`, `con-leche` (48,157 declarations, `--verified`), `con-ron`
  (48,157 declarations, `--verified`), and Lean default;
- exported constants contain only the permitted axioms `propext`,
  `Classical.choice`, `Quot.sound`; no `sorry` or introduced axiom in the
  Solution;
- 9 warning lines: 8 module-system notices for umbrella `Mathlib` imports
  (two each across `Challenge.lean` and the three Solution modules) and the
  intentional `Challenge.lean` sorry; zero proof-logic warnings.

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-marden.yml --ref feat/math-firehose -f expect=accept
```

## Step 0 live absence findings (2026-12-25)

- `mathlib4` `docs/1000.yaml` Q1568612: title `Marden's theorem` only, no
  `decl`, `decls`, or `url`.
- `mathlib4` code search `Marden`: 1 hit (`docs/1000.yaml`); open PRs: 0;
  issue search: issue #6091 `My 100 theorems` (list only).
- LTS `lefttosolve2/open-math-agents` `proofs/` tree: 0 `marden` hits in
  60,410 proof paths.
- `TauCetiProject/TauCeti` code search `Marden`: 3 unrelated Wilks/Fisher
  files; `LeanPool/lean-pool`: 0 hits.
- External Lean 4 proof found and disclosed: `math-proof/lemma`
  `Theorem/Set/Euclidean/Marden.lean` (543 lines, 0 banned tokens), adapted
  from `facebookresearch/atlas-lean` `MathlibExt/Geometry/Euclidean/Marden.lean`.
  It is not in Mathlib and has no Mathlib PR; this project certifies the
  exact locked statement including explicit derivative factorization and
  `‖f₁ - f₂‖ < c`.

## References

- M. Marden, *The geometry of the zeros of a polynomial in a complex variable*,
  Math. Surveys No. 3, Amer. Math. Soc. (1949); the result is usually dated
  to Marden (1945) in the literature cited in the task.
- D. Kalman, *An elementary proof of Marden's theorem*, Amer. Math. Monthly
  115 (2008), 330–338.
- Public proof reference: Atlas-Lean / MathProof formalization (see
  `MATHLIB_PR_FACTS.md`).
