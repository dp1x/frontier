# Mathlib upstream facts — Taussky's theorem on irreducibly diagonally dominant matrices

**Facts only. This is not PR text.** A human must write any Mathlib PR, review, or
Zulip prose and make any attribution or placement decision.

Collected 2026-12-27 via `gh api` / `curl` (no web search tool).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches Gershgorin circle theorem;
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

- `mathlib4` head `3b6ff0bc4f55` (tree 9,596 blob paths, `truncated: false`): path hits {'taussky': 0, 'diagonally': 17, 'gershgorin': 1}; code search `Taussky`=0, `diagonally dominant`=0.
- `TauCeti` head `28c6021624fd` (tree 53,055 blob paths, `truncated: true`): path hits {'taussky': 1, 'diagonally': 403, 'gershgorin': 1}; code search `Taussky`=5.
- `lean-pool` head `e022ef93dcde` (tree 54,307 blob paths, `truncated: true`): path hits {'taussky': 0, 'diagonally': 209, 'gershgorin': 0}; code search `Taussky`=11.
- `lemma` head `cbe7b5551e5a` (tree 38,880 blob paths, `truncated: true`): path hits {'taussky': 0, 'diagonally': 58, 'gershgorin': 0}; code search `Taussky`=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'taussky': 0, 'diagonally': 0, 'gershgorin': 0}; code search `Taussky`=0.
- `open-math-agents` head `ba960a86ed4c` (tree 55,488 blob paths, `truncated: true`): path hits {'taussky': 0, 'diagonally': 2, 'gershgorin': 0}; code search `Taussky`=2.

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- TauCetiProject/TauCeti TauCeti/LinearAlgebra/Matrix/IrreduciblyDiagDominant.lean (202 lines, 0 banned tokens; Matrix.det_ne_zero_of_isIrreduciblyDiagDominant: Taussky's theorem over normed fields)
- TauCetiProject/TauCeti TauCeti/Analysis/Matrix/OstrowskiTaussky.lean (125 lines, 0 banned tokens; Ostrowski-Taussky determinant inequality, different theorem)
- LeanPool/lean-pool LeanPool/GeneralizedRiemannHypothesis/Lib/General/Analysis/OstrowskiTaussky.lean (173 lines, 0 banned tokens; Ostrowski-Taussky inequality, different theorem)

## Formal declaration

Locked statement in `Challenge.lean`:

```lean
import Mathlib

/-- A square matrix `A` is *irreducible* (strongly connected off-diagonal support graph). -/
def MatrixIrreducible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (fun a b : Fin n => a ≠ b ∧ A a b ≠ 0) i j

/-- **Taussky's theorem (1948).** An irreducible, weakly diagonally dominant complex matrix
    with at least one strictly diagonally dominant row is invertible. -/
theorem taussky_invertible {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hIrr : MatrixIrreducible A)
    (hWeak : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ ‖A i i‖)
    (hStrict : ∃ i₀ : Fin n, ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ < ‖A i₀ i₀‖) :
    IsUnit A.det := by
  sorry
```

The Challenge predicate `MatrixIrreducible` is restated verbatim in Solution/Taussky/Main.lean so that the root-namespace wrapper has the same statement as the locked Challenge.

## Proof method (summary)

restates the Challenge predicate `MatrixIrreducible`; assumes `A.det = 0`, obtains a nonzero kernel vector via `Matrix.exists_mulVec_eq_zero_iff`, chooses a maximum-norm coordinate, proves the row bound and the edge-propagation lemma (a nonzero off-diagonal entry from a maximum-norm coordinate forces the target coordinate to have the same norm via nonnegative-sum equality), propagates along the `Relation.ReflTransGen` irreducibility chain to the strictly diagonally dominant row `i₀`, and derives a contradiction.

## CI facts

- Certified at commit `6a5d727dc3e8ad36c9ac6a2ed8b7ab4d312daa96` by run <https://github.com/dp1x/frontier/actions/runs/52124847852>.
- Reject-sorry smoke run: dispatch 52123611784 (<https://github.com/dp1x/frontier/actions/runs/52123611784>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,256 (build log)
- comparator Solution build jobs: 18,253 (comparator log)
- lean4lean checked declarations: 20,893
- con-leche accepted declarations: 20,892
- con-ron accepted declarations: 20,892
- build log warning lines: 5
- comparator log warning lines: 5
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, `Solution/Taussky/Main.lean`) plus the intentional
  `Challenge.lean` `sorry`; no proof-logic warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external TauCeti/LeanPool overlaps are disclosed above.
