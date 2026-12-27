# Brauer's ovals of Cassini theorem

Flagship Lean project certifying the locked Challenge statement for Brauer's ovals of Cassini theorem
(`brauer_ovals_of_cassini`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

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

## Proof architecture

All Solution modules are below 300 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`):

- `Solution/BrauerOvals/Main.lean` (128 lines): restates the Challenge helper `delRowSum`; proves `row_eq` (the eigenvector row equation `(μ - A r r) * v r = ∑_{k ≠ r} A r k * v k`), selects a maximum-norm coordinate `i` of `v` and a second index `j ≠ i` maximizing `‖v j‖` on `Finset.univ.erase i`, handles the `‖v j‖ = 0` branch by forcing `μ = A i i`, and in the positive branch bounds both rows by the deleted row sums before cancelling `‖v i‖ * ‖v j‖ > 0`.
- `Solution.lean` (9 lines): root-namespace wrapper matching `Challenge.lean`.

The helper definition `delRowSum` is restated verbatim in Solution/BrauerOvals/Main.lean so that the root-namespace wrapper has the same statement as the locked Challenge.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52124847877> certifies commit
`6a5d727dc3e8ad36c9ac6a2ed8b7ab4d312daa96` on `feat/math-firehose`:

- lake build jobs: 18,256 (build log)
- comparator Solution build jobs: 18,253 (comparator log)
- lean4lean checked declarations: 13,644
- con-leche accepted declarations: 13,643
- con-ron accepted declarations: 13,643
- build log warning lines: 5
- comparator log warning lines: 5
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices
  for the umbrella `Mathlib` imports (`Challenge.lean`,
  `Solution/BrauerOvals/Main.lean`) and the intentional `Challenge.lean` `sorry`
  declaration (build/comparator logs each have 5 and
  5 warning lines respectively).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-brauer-ovals.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke test is run dispatch 52123599773 (<https://github.com/dp1x/frontier/actions/runs/52123599773>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`. The scaffold push (run
`52123585029`) ran the default-accept comparator and failed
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

- `mathlib4` head `3b6ff0bc4f55` (tree 9,596 blob paths, `truncated: false`): path hits {'brauer': 1, 'cassini': 0, 'gershgorin': 1}; code search `Brauer Cassini`=0.
- `TauCeti` head `28c6021624fd` (tree 53,055 blob paths, `truncated: true`): path hits {'brauer': 55, 'cassini': 0, 'gershgorin': 1}; code search `Brauer Cassini`=2.
- `lean-pool` head `e022ef93dcde` (tree 54,307 blob paths, `truncated: true`): path hits {'brauer': 95, 'cassini': 0, 'gershgorin': 0}; code search `Brauer Cassini`=0.
- `lemma` head `cbe7b5551e5a` (tree 38,880 blob paths, `truncated: true`): path hits {'brauer': 2, 'cassini': 3, 'gershgorin': 0}; code search `Brauer Cassini`=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'brauer': 0, 'cassini': 0, 'gershgorin': 0}; code search `Brauer Cassini`=0.
- `open-math-agents` head `ba960a86ed4c` (tree 55,488 blob paths, `truncated: true`): path hits {'brauer': 0, 'cassini': 0, 'gershgorin': 0}; code search `Brauer Cassini`=0.

- `docs/1000.yaml` matches at `v4.36.0` and `master`: Gershgorin circle theorem, Brauer–Suzuki theorem, Albert–Brauer–Hasse–Noether theorem, Alperin–Brauer–Gorenstein theorem, Brauer's theorem on induced characters, Brauer's three main theorems, Brauer–Nesbitt theorem, Brauer–Siegel theorem, Brauer–Suzuki–Wall theorem, Brauer–Cartan–Hua theorem; none is the
  target theorem.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
- TauCetiProject/TauCeti TauCeti/LinearAlgebra/Matrix/BrauerOvals.lean (428 lines, 0 banned tokens; Matrix.brauerSet, Matrix.spectrum_subset_brauerSet: Brauer's ovals of Cassini over normed fields)
- TauCetiProject/TauCeti TauCeti/LinearAlgebra/Matrix/BrualdiLemniscates.lean (202 lines, 0 banned tokens; Brualdi set subset Brauer set)

This certification is of the locked Challenge statements via our own Solution;
it is not a claim of novelty or priority, and the external overlaps above
substantially predate this work.

## References

- The project brief attributes the theorem to the named author/year in the
  Challenge docstring; bibliographic details were not independently verified in
  this workspace.
