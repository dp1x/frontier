# Petrović's inequality (1932), weighted form, superadditivity, and strict equality case

Flagship Lean project certifying the locked Challenge statement for Petrović's inequality (1932), weighted form, superadditivity, and strict equality case
(`petrovic_full`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

```lean
import Mathlib

/-- **Petrović's inequality (1932)** for convex real functions on a set `s` containing `0`:
    (1) Standard `n ≥ 1` form: `∑ f(xᵢ) ≤ f(∑ xᵢ) + (n - 1) f(0)`.
    (2) Weighted form for `pᵢ ≥ 1`: `∑ pᵢ f(xᵢ) ≤ f(∑ pᵢ xᵢ) + (∑ pᵢ - 1) f(0)`.
    (3) Superadditivity corollary when `f 0 ≤ 0`: `∑ f(xᵢ) ≤ f(∑ xᵢ)`.
    (4) Exact equality characterization under `StrictConvexOn` when `0 < ∑ xᵢ`. -/
theorem petrovic_full {s : Set ℝ} {f : ℝ → ℝ} :
    (ConvexOn ℝ s f → (0 : ℝ) ∈ s →
      (∀ {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ),
        (∀ i, 0 ≤ x i) → (∑ i : Fin n, x i) ∈ s →
        ∑ i : Fin n, f (x i) ≤ f (∑ i : Fin n, x i) + ((n : ℝ) - 1) * f 0) ∧
      (∀ {n : ℕ} (hn : 1 ≤ n) (p x : Fin n → ℝ),
        (∀ i, 1 ≤ p i) → (∀ i, 0 ≤ x i) → (∑ i : Fin n, p i * x i) ∈ s →
        ∑ i : Fin n, p i * f (x i) ≤
          f (∑ i : Fin n, p i * x i) + ((∑ i : Fin n, p i) - 1) * f 0) ∧
      (f 0 ≤ 0 → ∀ {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ),
        (∀ i, 0 ≤ x i) → (∑ i : Fin n, x i) ∈ s →
        ∑ i : Fin n, f (x i) ≤ f (∑ i : Fin n, x i))) ∧
    (StrictConvexOn ℝ s f → (0 : ℝ) ∈ s →
      ∀ {n : ℕ} (x : Fin n → ℝ),
        (∀ i, 0 ≤ x i) → (∑ i : Fin n, x i) ∈ s → 0 < ∑ i : Fin n, x i →
        (∑ i : Fin n, f (x i) = f (∑ i : Fin n, x i) + ((n : ℝ) - 1) * f 0 ↔
          ∀ i j : Fin n, x i ≠ 0 → x j ≠ 0 → i = j)) := by
  sorry
```

## Proof architecture

All Solution modules are at most 220 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`; no deprecated `if_pos`/`if_neg`/`if_true`/`if_false`/`push_neg` or `simp` over `@[simps]`):

- `Solution/Petrovic/Helpers.lean` (122 lines): proves `petrovic_weighted`: the weighted convex inequality `∑ pᵢ f(xᵢ) ≤ f(∑ pᵢ xᵢ) + (∑ pᵢ - 1) f(0)` for pᵢ ≥ 1 and xᵢ ≥ 0, splitting the zero-sum and positive-sum cases and applying `ConvexOn.2` to `tᵢ = xᵢ/S`.
- `Solution/Petrovic/Convex.lean` (41 lines): proves `petrovic_convex_part`: specializes the weighted result to pᵢ = 1 for the standard Petrović form, records the weighted form, and derives the superadditive form when f 0 ≤ 0.
- `Solution/Petrovic/Strict.lean` (166 lines): proves `petrovic_strict_part`: under `StrictConvexOn` with S = ∑ xᵢ > 0, constructs the convex-combination majorant `gᵢ = (xᵢ/S) f(S) + (1 - xᵢ/S) f(0)`, shows `f(xᵢ) = gᵢ ↔ xᵢ = 0 ∨ xᵢ = S`, and turns equality of sums into at most one nonzero entry.
- `Solution/Petrovic/Main.lean` (25 lines): assembles `petrovic_full_aux` from the convex and strict parts.
- `Solution.lean` (21 lines): root-namespace wrapper matching `Challenge.lean`.

The theorem is the locked Challenge statement `petrovic_full`. No helper definitions beyond Mathlib are needed; the proof is classical.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52172295913> certifies commit
`e01abeb676177e22e84409358edc146bf6ac10a4` on `feat/math-firehose`:

- lake build jobs: 18,262 (build log)
- comparator Solution build jobs: 18,259 (comparator log)
- lean4lean checked declarations: 11,939
- con-leche accepted declarations: 11,938
- con-ron accepted declarations: 11,938
- build log warning lines: 16
- comparator log warning lines: 16
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices
  for the umbrella `Mathlib` imports (`Challenge.lean`, the Solution modules,
  `Solution.lean`), the intentional `Challenge.lean` `sorry` declaration, and
  any linter style or unused-variable notice (build/comparator logs each have
  16 and 16 warning lines respectively; no
  proof-logic warnings or deprecated-lemma warnings).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-petrovic.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke test is dispatch 52169993406 (<https://github.com/dp1x/frontier/actions/runs/52169993406>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`.

## Live absence gate (2026-12-27T20:53:56Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. Absence in truncated
retrievals is not proof of absence. No complete proof of the locked statement
or open `mathlib4` PR was found in `mathlib4`; open PR/issue queries were
`4` (all zero: `true`; an unrelated open PR #41477
matched the broad "Ky Fan" phrase search in the Ky Fan target).

- `mathlib4` head `edb16c160bec` (tree 9,598 blob paths, `truncated: false`): path hits {'petrovic': 0}; code search `Petrovic`=0, `Petrović`=0.
- `TauCeti` head `cfcbe3fbcc2f` (tree 53,036 blob paths, `truncated: true`): path hits {'petrovic': 0}; code search `Petrovic`=0.
- `lean-pool` head `46a610aed8f0` (tree 54,320 blob paths, `truncated: true`): path hits {'petrovic': 0}; code search `Petrovic`=0.
- `lemma` head `0ad2c2673cc5` (tree 38,549 blob paths, `truncated: true`): path hits {'petrovic': 0}; code search `Petrovic`=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'petrovic': 0}; code search `Petrovic`=0.
- `open-math-agents` head `5d5e326dab61` (tree 54,646 blob paths, `truncated: true`): path hits {'petrovic': 0}; code search `Petrovic`=0.

- `docs/1000.yaml` matches at `v4.36.0` and `master`: (none); none is the
  target theorem.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
- All six repositories: tree path hits for petrovic/petrovi = 0; code searches for Petrovic (and Petrović on mathlib4) = 0 with no result truncation; docs/1000.yaml at v4.36.0 and master have 0 matches for petrovic/petrović; mathlib4 open PR and issue searches for Petrovic and Petrović both total_count 0. No overlap found in the live gate.

This certification is of the locked Challenge statements via our own Solution;
it is not a claim of novelty or priority, and the external overlaps above
substantially predate this work.

## References

- The project brief attributes the theorem to the named author/year in the
  Challenge docstring; bibliographic details were not independently verified in
  this workspace.
