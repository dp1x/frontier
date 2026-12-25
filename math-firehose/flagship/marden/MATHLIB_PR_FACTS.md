# Mathlib upstream facts — Marden's theorem

**Facts only. This is not PR text.** A human must write any Mathlib PR,
review, or Zulip prose and make any attribution or placement decision.

Collected 2026-12-25 via `gh api` / `curl` (no web search tool).

## Target and absence in Mathlib

- `docs/1000.yaml` at `v4.36.0`: `Q1568612: title: Marden's theorem` with no
  `decl`, `decls`, or `url` field.
- `mathlib4` GitHub code search `Marden`: 1 hit, `docs/1000.yaml` only.
- `mathlib4` open PR search `Marden`: 0; issue search: issue #6091
  (`My 100 theorems`, the target list) only.
- LTS proofs index (`lefttosolve2/open-math-agents` recursive tree at
  `main`, 63,015 paths, 60,410 under `proofs/`): 0 `marden` hits.
- `TauCetiProject/TauCeti` code search `Marden`: 3 hits in
  `Probability/Distributions/Wilks/*` (unrelated mentions).
- `LeanPool/lean-pool` code search `Marden`: 0 hits.

## External Lean 4 proof found during the live gate (disclosed)

- `math-proof/lemma` `Theorem/Set/Euclidean/Marden.lean` (543 lines; 0
  `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`), copied/adapted from
  `facebookresearch/atlas-lean` `MathlibExt/Geometry/Euclidean/Marden.lean`.
  It proves existence of critical points `f1 f2` with
  `roots p' = {f1, f2}`, equal midpoint distance sums `L`, and strict tangent
  inequalities on all three sides. It does **not** state the explicit
  quadratic factorization `p' = C 3 * (X - C f1) * (X - C f2)` or the
  strict focal-length bound `‖f1 - f2‖ < L` as a separate conjunct.
- It is not in Mathlib, is not a Mathlib PR, and is disclosed here as a
  public proof reference. The Solution in this project adapts the cyclic /
  complex-norm lemma structure and adds the exact locked Challenge statement's
  factorization and focal-length strictness.

## Formal declaration

The locked statement is in `Challenge.lean`:

```lean
def IsSteinerInellipseFoci (z₁ z₂ z₃ f₁ f₂ : ℂ) : Prop :=
  ∃ c : ℝ, ‖f₁ - f₂‖ < c ∧
    let m₁ := (z₂ + z₃) / 2
    let m₂ := (z₃ + z₁) / 2
    let m₃ := (z₁ + z₂) / 2
    (‖m₁ - f₁‖ + ‖m₁ - f₂‖ = c) ∧
    (‖m₂ - f₁‖ + ‖m₂ - f₂‖ = c) ∧
    (‖m₃ - f₁‖ + ‖m₃ - f₂‖ = c) ∧
    (∀ t : ℝ, t ≠ 0 → c < ‖m₁ + t • (z₂ - z₃) - f₁‖ + ‖m₁ + t • (z₂ - z₃) - f₂‖) ∧
    (∀ t : ℝ, t ≠ 0 → c < ‖m₂ + t • (z₃ - z₁) - f₁‖ + ‖m₂ + t • (z₃ - z₁) - f₂‖) ∧
    (∀ t : ℝ, t ≠ 0 → c < ‖m₃ + t • (z₁ - z₂) - f₁‖ + ‖m₃ + t • (z₁ - z₂) - f₂‖)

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

## Proof method

1. Non-collinearity is converted to the ordered side condition
   `((b-a)/(c-a)).im ≠ 0` for `(a,b,c)=(z₂,z₃,z₁)`; cyclic area identities
   give the other two side conditions.
2. Vieta's quadratic root formulas give `f₁, f₂` with
   `f₁+f₂ = 2(a+b+c)/3`, `f₁ f₂ = (ab+bc+ca)/3`, and the explicit
   factorization `p' = C 3 * (X - C f₁) * (X - C f₂)`.
3. Midpoint identities and the parallelogram law show the three midpoint
   distance sums are equal to `L`. Normalizing by the side vector shows the
   focus normalized vectors satisfy `u v = -1/12` with `u.im ≠ 0`; a complex
   `SameRay` argument gives strict triangle inequality, hence strict tangent
   inequalities for all three sides.
4. The exact identity
   `(‖u‖+‖v‖)² - ‖u-v‖² = 2(‖u‖‖v‖ + Re(u conj v))`
   combined with `conj v = -k u` and `u.im ≠ 0` yields
   `‖u‖+‖v‖ > ‖u-v‖`, hence `‖f₁-f₂‖ < L`.

## CI facts

- Certified at commit `ba267f9d0a8b3b256707513f786eb6917856e1ae` by
  <https://github.com/dp1x/frontier/actions/runs/51787043385>.
- `lake build` succeeded (18,257 jobs).
- `lake comparator --config comparator.json --paranoid` exit 0; all six
  kernels accepted (Lean paranoid, `lean4lean` 48,158 declarations,
  `nanoda`, `con-leche` 48,157 declarations `--verified`, `con-ron`
  48,157 declarations `--verified`, Lean default).
- Comparator export lists only permitted axioms `propext`,
  `Classical.choice`, `Quot.sound`.
- 9 build-log warnings: 8 module-system notices for umbrella `Mathlib`
  imports plus the intentional `Challenge.lean` sorry.
- Verification was CI-only; no local Lean build is evidence.
