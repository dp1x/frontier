# Mathlib upstream facts: Sinkhorn's theorem

**Facts only. This is not PR text.** Mathlib's 2026 AI policy requires the human to write the
Zulip thread / PR description / review comments. An agent must not draft the prose that gets
posted.

## Target and absence

- Target: **Q7524563** *Sinkhorn's theorem*; mathlib4 `docs/1000.yaml` entry has a title only,
  no `decl`/`decls`/`url`.
- Absence gate (recorded 2026-12-24, `PROOF_PLAN.md` §2):
  - GitHub repositories `sinkhorn lean`: 1 hit, unrelated
    (`77ig/foregger-sinkhorn-tie-point-disproof`, a Foregger–Sinkhorn tie-point disproof).
  - mathlib4 code search `sinkhorn` and `Sinkhorn`: 1 hit each, `docs/1000.yaml` (the target
    list itself); Loogle `Sinkhorn`: unknown identifier.
  - mathlib4 open PRs `sinkhorn`: `total=0`.
  - LTS proofs index (`lefttosolve2/open-math-agents`): 0 `sinkhorn` code hits.
- Parked `lefttosolve` PR `#331869` (LovaszConjecture dense variant): **open** at gate time.

## The formalized declaration

```lean
theorem sinkhorn {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) :
    ∃ (r s : Fin n → ℝ), (∀ i, 0 < r i) ∧ (∀ j, 0 < s j) ∧
      (Matrix.diagonal r * A * Matrix.diagonal s ∈ doublyStochastic ℝ (Fin n)) ∧
      (∀ r' s' : Fin n → ℝ, (∀ i, 0 < r' i) → (∀ j, 0 < s' j) →
        Matrix.diagonal r' * A * Matrix.diagonal s' ∈ doublyStochastic ℝ (Fin n) →
        ∃ c : ℝ, 0 < c ∧ (∀ i, r' i = c * r i) ∧ (∀ j, s' j = c⁻¹ * s j))
```

- The statement uses Mathlib's existing `doublyStochastic`
  (`Mathlib/Analysis/Convex/DoublyStochasticMatrix.lean`, with
  `mem_doublyStochastic_iff_sum`); no new predicate is introduced.
- Main proof entries: `Sinkhorn.exists_scaling`, `Sinkhorn.uniqueness`
  (`Solution/Sinkhorn/Existence.lean`, `Solution/Sinkhorn/Uniqueness.lean`);
  `Solution/Sinkhorn/Main.lean` declares the root-namespace theorem.
- `Solution/` has 4 files and 736 Lean lines; 0 `sorry` and 0 banned tokens
  (`math-firehose/lint.py`: `0 violation(s) in 4 file(s) checked`).

## Pin

- `leanprover/lean4:v4.36.0`
  (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- Mathlib `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

## Kernel evidence

- CI: <https://github.com/dp1x/frontier/actions/runs/51568451800>
  (`flagship-sinkhorn`, commit `796fb72`, success). Smoke test first:
  run 51565497677 (commit `3094401`) with `expect: reject-sorry` green.
- `lake comparator --config comparator.json --paranoid`: exit 0; accepted by
  Lean paranoid, `lean4lean` (20686 declarations), `nanoda`, `con-leche`
  (20685 declarations), `con-ron` (20685 declarations), Lean default.
  Verbatim tail: `Your solution is okay!`
- Axioms exactly `{propext, Classical.choice, Quot.sound}`; no `sorryAx`.
- Build warnings: 5 total, all cosmetic or structural:
  - 4 × module-system notice for umbrella `import Mathlib`
    (`Challenge.lean` and `Solution/Sinkhorn/Basic.lean`, each built twice);
  - 1 × intentional `declaration uses sorry` in `Challenge.lean`.

## Key lemmas (names as in the Solution)

- `Sinkhorn.scaled_apply`, `Sinkhorn.uniqueness` (`Uniqueness.lean`)
- `Sinkhorn.cost`, `Sinkhorn.cost_continuous`, `Sinkhorn.cost_translation`
  (`Existence.lean`)
- `Sinkhorn.exp_ge_sq_half`, `Sinkhorn.psi_lower`, `Sinkhorn.psi_ge_of_large` (`Existence.lean`)
- `Sinkhorn.trap`, `Sinkhorn.exists_minimizer` (`Existence.lean`)
- `Sinkhorn.first_order_row`, `Sinkhorn.first_order_col`, `Sinkhorn.exists_scaling`
  (`Existence.lean`)
- `sinkhorn` (`Main.lean`)

## Imports

- `Solution/Sinkhorn/Basic.lean` is the umbrella `import Mathlib`; no import minimization has been
  run. `lake exe shake` on CI would be required before an upstream proposal.

## Placement candidates (undecided)

- `Mathlib/Analysis/Convex/DoublyStochasticMatrix.lean` (the predicate and
  `mem_doublyStochastic_iff_sum` already live there).
- A new file, e.g. `Mathlib/Analysis/Convex/Sinkhorn.lean`.
  The actual placement is a reviewer decision.

## Reference implementation

None. The proof is original to this staging (log-sum-exp minimization with an explicit
one-dimensional coercivity trap; elementary max/min uniqueness argument), written for the
exact `Challenge.lean` statement and checked by the six-kernel comparator on CI.

## AI-assistance facts for the disclosure

- Harness: **OpenCode** (`opencode` agent runtime).
- Model of this session: **Muse Ember 1.1 Free** (`opencode`).
- mathlib4 has a **`LLM-generated`** label (verified in
  `.github/workflows/labels_from_comment.yml` at the pin); it is applied by commenting
  `LLM-generated` on the PR.
