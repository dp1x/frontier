# Mathlib upstream facts — Petrović's inequality (1932), weighted form, superadditivity, and strict equality case

**Facts only. This is not PR text.** A human must write any Mathlib PR, review, or
Zulip prose and make any attribution or placement decision.

Collected 2026-12-27 via `gh api` / `curl` (no web search tool).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches (none);
  no target theorem entry.
- `mathlib4` open PRs and issues (`search/issues`): 4 queries for this
  target, all-zero flag `true` (except the disclosed unrelated
  open PR #41477 matching the broad "Ky Fan" phrase; it is a Hilbert-Schmidt
  inner product/norm PR, not the scalar inequality).
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. The live gate's six-repository tree/code results and
  truncation flags are recorded below and in `VERIFICATION.json`.

## Live absence gate (2026-12-27T20:53:56Z)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and open-math-agents
are `truncated: true` in the recursive API; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `edb16c160bec` (tree 9,598 blob paths, `truncated: false`): path hits {'petrovic': 0}; code search `Petrovic`=0, `Petrović`=0.
- `TauCeti` head `cfcbe3fbcc2f` (tree 53,036 blob paths, `truncated: true`): path hits {'petrovic': 0}; code search `Petrovic`=0.
- `lean-pool` head `46a610aed8f0` (tree 54,320 blob paths, `truncated: true`): path hits {'petrovic': 0}; code search `Petrovic`=0.
- `lemma` head `0ad2c2673cc5` (tree 38,549 blob paths, `truncated: true`): path hits {'petrovic': 0}; code search `Petrovic`=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'petrovic': 0}; code search `Petrovic`=0.
- `open-math-agents` head `5d5e326dab61` (tree 54,646 blob paths, `truncated: true`): path hits {'petrovic': 0}; code search `Petrovic`=0.

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- All six repositories: tree path hits for petrovic/petrovi = 0; code searches for Petrovic (and Petrović on mathlib4) = 0 with no result truncation; docs/1000.yaml at v4.36.0 and master have 0 matches for petrovic/petrović; mathlib4 open PR and issue searches for Petrovic and Petrović both total_count 0. No overlap found in the live gate.

## Formal declaration

Locked statement in `Challenge.lean`:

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

The theorem is the locked Challenge statement `petrovic_full`. No helper definitions beyond Mathlib are needed; the proof is classical.

## Proof method (summary)

proves `petrovic_weighted`: the weighted convex inequality `∑ pᵢ f(xᵢ) ≤ f(∑ pᵢ xᵢ) + (∑ pᵢ - 1) f(0)` for pᵢ ≥ 1 and xᵢ ≥ 0, splitting the zero-sum and positive-sum cases and applying `ConvexOn.2` to `tᵢ = xᵢ/S`; assembles `petrovic_full_aux` from the convex and strict parts.

## CI facts

- Certified at commit `e01abeb676177e22e84409358edc146bf6ac10a4` by run <https://github.com/dp1x/frontier/actions/runs/52172295913>.
- Reject-sorry smoke run: dispatch 52169993406 (<https://github.com/dp1x/frontier/actions/runs/52169993406>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,262 (build log)
- comparator Solution build jobs: 18,259 (comparator log)
- lean4lean checked declarations: 11,939
- con-leche accepted declarations: 11,938
- con-ron accepted declarations: 11,938
- build log warning lines: 16
- comparator log warning lines: 16
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, Solution modules, `Solution.lean`), the intentional
  `Challenge.lean` `sorry`, and any linter style or unused-variable notice; no
  proof-logic warnings or deprecated-lemma warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external overlaps are disclosed above.
