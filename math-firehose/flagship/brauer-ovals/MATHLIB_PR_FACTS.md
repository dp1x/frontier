# Mathlib upstream facts — Brauer's ovals of Cassini theorem

**Facts only. This is not PR text.** A human must write any Mathlib PR, review, or
Zulip prose and make any attribution or placement decision.

Collected 2026-12-27 via `gh api` / `curl` (no web search tool).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches Gershgorin circle theorem, Brauer–Suzuki theorem, Albert–Brauer–Hasse–Noether theorem, Alperin–Brauer–Gorenstein theorem, Brauer's theorem on induced characters, Brauer's three main theorems, Brauer–Nesbitt theorem, Brauer–Siegel theorem, Brauer–Suzuki–Wall theorem, Brauer–Cartan–Hua theorem;
  no target theorem entry.
- `mathlib4` recursive tree API at `master` (`3b6ff0bc4f55`, 9,596 blob paths,
  `truncated: false`): no Brauer ovals / Ryser permanent / Taussky path hit
  (`brauer` 1 is `Algebra/BrauerGroup/Defs.lean`; `permanent` 1 is
  `LinearAlgebra/Matrix/Permanent.lean`; `gershgorin` 1 is
  `LinearAlgebra/Matrix/Gershgorin.lean`).
- `mathlib4` code search (`search/code`): `Brauer Cassini` 0, `Ryser permanent`
  0, `Taussky` 0, `diagonally dominant` 0; `Matrix.permanent` 2 files
  (`LinearAlgebra/Matrix/Permanent.lean`, `NumberTheory/NumberField/Discriminant/Basic.lean`);
  no result list truncated.
- `mathlib4` open PRs and issues (`search/issues`, 12 queries over Brauer
  Cassini, ovals of Cassini, Ryser permanent, Ryser formula, Taussky,
  diagonally dominant): all total counts 0.
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. Related Mathlib infrastructure exists: the permanent
  definition and lemmas, Gershgorin's circle theorem, and matrix spectral
  machinery.

## Live 4-check absence gate (2026-12-27)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and
open-math-agents are `truncated: true`; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `3b6ff0bc4f55` (tree 9,596 blob paths, `truncated: false`): path hits {'brauer': 1, 'cassini': 0, 'gershgorin': 1}; code search `Brauer Cassini`=0.
- `TauCeti` head `28c6021624fd` (tree 53,055 blob paths, `truncated: true`): path hits {'brauer': 55, 'cassini': 0, 'gershgorin': 1}; code search `Brauer Cassini`=2.
- `lean-pool` head `e022ef93dcde` (tree 54,307 blob paths, `truncated: true`): path hits {'brauer': 95, 'cassini': 0, 'gershgorin': 0}; code search `Brauer Cassini`=0.
- `lemma` head `cbe7b5551e5a` (tree 38,880 blob paths, `truncated: true`): path hits {'brauer': 2, 'cassini': 3, 'gershgorin': 0}; code search `Brauer Cassini`=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'brauer': 0, 'cassini': 0, 'gershgorin': 0}; code search `Brauer Cassini`=0.
- `open-math-agents` head `ba960a86ed4c` (tree 55,488 blob paths, `truncated: true`): path hits {'brauer': 0, 'cassini': 0, 'gershgorin': 0}; code search `Brauer Cassini`=0.

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- TauCetiProject/TauCeti TauCeti/LinearAlgebra/Matrix/BrauerOvals.lean (428 lines, 0 banned tokens; Matrix.brauerSet, Matrix.spectrum_subset_brauerSet: Brauer's ovals of Cassini over normed fields)
- TauCetiProject/TauCeti TauCeti/LinearAlgebra/Matrix/BrualdiLemniscates.lean (202 lines, 0 banned tokens; Brualdi set subset Brauer set)

## Formal declaration

Locked statement in `Challenge.lean`:

```lean
import Mathlib

/-- Deleted absolute row sum `R_i(A) = ∑_{j ≠ i} ‖A i j‖`. -/
noncomputable def delRowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖A i j‖

/-- **Brauer's ovals of Cassini theorem (1947).** For any `n × n` complex matrix with
    `n ≥ 2` and any eigenvalue `μ` of `A`, there exist distinct indices `i ≠ j` such that
    `‖μ - A i i‖ * ‖μ - A j j‖ ≤ delRowSum A i * delRowSum A j`. -/
theorem brauer_ovals_of_cassini {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (hEig : ∃ v : Fin n → ℂ, v ≠ 0 ∧ A.mulVec v = μ • v) :
    ∃ i j : Fin n, i ≠ j ∧
      ‖μ - A i i‖ * ‖μ - A j j‖ ≤ delRowSum A i * delRowSum A j := by
  sorry
```

The helper definition `delRowSum` is restated verbatim in Solution/BrauerOvals/Main.lean so that the root-namespace wrapper has the same statement as the locked Challenge.

## Proof method (summary)

restates the Challenge helper `delRowSum`; proves `row_eq` (the eigenvector row equation `(μ - A r r) * v r = ∑_{k ≠ r} A r k * v k`), selects a maximum-norm coordinate `i` of `v` and a second index `j ≠ i` maximizing `‖v j‖` on `Finset.univ.erase i`, handles the `‖v j‖ = 0` branch by forcing `μ = A i i`, and in the positive branch bounds both rows by the deleted row sums before cancelling `‖v i‖ * ‖v j‖ > 0`.

## CI facts

- Certified at commit `6a5d727dc3e8ad36c9ac6a2ed8b7ab4d312daa96` by run <https://github.com/dp1x/frontier/actions/runs/52124847877>.
- Reject-sorry smoke run: dispatch 52123599773 (<https://github.com/dp1x/frontier/actions/runs/52123599773>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,256 (build log)
- comparator Solution build jobs: 18,253 (comparator log)
- lean4lean checked declarations: 13,644
- con-leche accepted declarations: 13,643
- con-ron accepted declarations: 13,643
- build log warning lines: 5
- comparator log warning lines: 5
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, `Solution/BrauerOvals/Main.lean`) plus the intentional
  `Challenge.lean` `sorry`; no proof-logic warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external TauCeti/LeanPool overlaps are disclosed above.
