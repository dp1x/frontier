# Taussky's theorem on irreducibly diagonally dominant matrices

Flagship Lean project certifying the locked Challenge statement for Taussky's theorem on irreducibly diagonally dominant matrices
(`taussky_invertible`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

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

## Proof architecture

All Solution modules are below 300 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`):

- `Solution/Taussky/Main.lean` (127 lines): restates the Challenge predicate `MatrixIrreducible`; assumes `A.det = 0`, obtains a nonzero kernel vector via `Matrix.exists_mulVec_eq_zero_iff`, chooses a maximum-norm coordinate, proves the row bound and the edge-propagation lemma (a nonzero off-diagonal entry from a maximum-norm coordinate forces the target coordinate to have the same norm via nonnegative-sum equality), propagates along the `Relation.ReflTransGen` irreducibility chain to the strictly diagonally dominant row `i₀`, and derives a contradiction.
- `Solution.lean` (10 lines): root-namespace wrapper matching `Challenge.lean`.

The Challenge predicate `MatrixIrreducible` is restated verbatim in Solution/Taussky/Main.lean so that the root-namespace wrapper has the same statement as the locked Challenge.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52124847852> certifies commit
`6a5d727dc3e8ad36c9ac6a2ed8b7ab4d312daa96` on `feat/math-firehose`:

- lake build jobs: 18,256 (build log)
- comparator Solution build jobs: 18,253 (comparator log)
- lean4lean checked declarations: 20,893
- con-leche accepted declarations: 20,892
- con-ron accepted declarations: 20,892
- build log warning lines: 5
- comparator log warning lines: 5
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices
  for the umbrella `Mathlib` imports (`Challenge.lean`,
  `Solution/Taussky/Main.lean`) and the intentional `Challenge.lean` `sorry`
  declaration (build/comparator logs each have 5 and
  5 warning lines respectively).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-taussky.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke test is run dispatch 52123611784 (<https://github.com/dp1x/frontier/actions/runs/52123611784>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`. The scaffold push (run
`52123585148`) ran the default-accept comparator and failed
as expected before the smoke dispatch; the workflow caller is registered and
usable for accept dispatches.

## Live absence gate (2026-12-27T14:32:06Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. Absence in truncated
retrievals is not proof of absence. No complete proof of the locked statement
or open `mathlib4` PR was found in `mathlib4`; open PR/issue queries were
`4` (all zero: `true`).

- `mathlib4` head `3b6ff0bc4f55` (tree 9,596 blob paths, `truncated: false`): path hits {'taussky': 0, 'diagonally': 17, 'gershgorin': 1}; code search `Taussky`=0, `diagonally dominant`=0.
- `TauCeti` head `28c6021624fd` (tree 53,055 blob paths, `truncated: true`): path hits {'taussky': 1, 'diagonally': 403, 'gershgorin': 1}; code search `Taussky`=5.
- `lean-pool` head `e022ef93dcde` (tree 54,307 blob paths, `truncated: true`): path hits {'taussky': 0, 'diagonally': 209, 'gershgorin': 0}; code search `Taussky`=11.
- `lemma` head `cbe7b5551e5a` (tree 38,880 blob paths, `truncated: true`): path hits {'taussky': 0, 'diagonally': 58, 'gershgorin': 0}; code search `Taussky`=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'taussky': 0, 'diagonally': 0, 'gershgorin': 0}; code search `Taussky`=0.
- `open-math-agents` head `ba960a86ed4c` (tree 55,488 blob paths, `truncated: true`): path hits {'taussky': 0, 'diagonally': 2, 'gershgorin': 0}; code search `Taussky`=2.

- `docs/1000.yaml` matches at `v4.36.0` and `master`: Gershgorin circle theorem; none is the
  target theorem.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
- TauCetiProject/TauCeti TauCeti/LinearAlgebra/Matrix/IrreduciblyDiagDominant.lean (202 lines, 0 banned tokens; Matrix.det_ne_zero_of_isIrreduciblyDiagDominant: Taussky's theorem over normed fields)
- TauCetiProject/TauCeti TauCeti/Analysis/Matrix/OstrowskiTaussky.lean (125 lines, 0 banned tokens; Ostrowski-Taussky determinant inequality, different theorem)
- LeanPool/lean-pool LeanPool/GeneralizedRiemannHypothesis/Lib/General/Analysis/OstrowskiTaussky.lean (173 lines, 0 banned tokens; Ostrowski-Taussky inequality, different theorem)

This certification is of the locked Challenge statements via our own Solution;
it is not a claim of novelty or priority, and the external overlaps above
substantially predate this work.

## References

- The project brief attributes the theorem to the named author/year in the
  Challenge docstring; bibliographic details were not independently verified in
  this workspace.
