# Ryser's permanent formula

Flagship Lean project certifying the locked Challenge statement for Ryser's permanent formula
(`ryser_permanent`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

```lean
import Mathlib

/-- **Ryser's permanent formula (1963).** For any `n × n` matrix `A` over any
    commutative ring `R` (including `n = 0` and nonzero characteristic),
    `A.permanent = ∑ S : Finset (Fin n), (-1) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, A i j`. -/
theorem ryser_permanent {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.permanent =
      ∑ S : Finset (Fin n),
        (-1 : R) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, A i j := by
  sorry
```

## Proof architecture

All Solution modules are below 300 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`):

- `Solution/RyserPermanent/Main.lean` (295 lines): proves the powerset inclusion-exclusion identity `sum_powerset_neg_one_pow` by induction, evaluates the fixed-function subset sum `inner_sum_eq_indicator` via the bijection `T ↦ univ.image f ∪ T` and cardinal arithmetic, rewrites `A.permanent` using `Matrix.permanent_transpose` to align the argument order, expands the product of row sums with `Finset.sum_prod_piFinset`, swaps the sums with `Finset.sum_comm`, and identifies the surviving functions as bijections/permutations via `Equiv.ofBijective`.
- `Solution.lean` (9 lines): root-namespace wrapper matching `Challenge.lean`.

The theorem holds for all n : Nat (including n = 0) and all commutative rings R; the proof does not assume a field or characteristic zero.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52125426578> certifies commit
`841f4e8263dc26b80c772ab80ae1da68c294b0e2` on `feat/math-firehose`:

- lake build jobs: 18,256 (build log)
- comparator Solution build jobs: 18,253 (comparator log)
- lean4lean checked declarations: 5,967
- con-leche accepted declarations: 5,966
- con-ron accepted declarations: 5,966
- build log warning lines: 5
- comparator log warning lines: 5
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices
  for the umbrella `Mathlib` imports (`Challenge.lean`,
  `Solution/RyserPermanent/Main.lean`) and the intentional `Challenge.lean` `sorry`
  declaration (build/comparator logs each have 5 and
  5 warning lines respectively).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-ryser-permanent.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke test is run dispatch 52123605820 (<https://github.com/dp1x/frontier/actions/runs/52123605820>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`. The scaffold push (run
`52123585113`) ran the default-accept comparator and failed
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

- `mathlib4` head `3b6ff0bc4f55` (tree 9,596 blob paths, `truncated: false`): path hits {'ryser': 0, 'permanent': 1}; code search `Ryser permanent`=0, `Matrix.permanent`=2.
- `TauCeti` head `28c6021624fd` (tree 53,055 blob paths, `truncated: true`): path hits {'ryser': 3, 'permanent': 3}; code search `Ryser permanent`=2.
- `lean-pool` head `e022ef93dcde` (tree 54,307 blob paths, `truncated: true`): path hits {'ryser': 0, 'permanent': 1}; code search `Ryser permanent`=0.
- `lemma` head `cbe7b5551e5a` (tree 38,880 blob paths, `truncated: true`): path hits {'ryser': 2, 'permanent': 2}; code search `Ryser permanent`=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'ryser': 0, 'permanent': 0}; code search `Ryser permanent`=0.
- `open-math-agents` head `ba960a86ed4c` (tree 55,488 blob paths, `truncated: true`): path hits {'ryser': 2, 'permanent': 17}; code search `Ryser permanent`=19.

- `docs/1000.yaml` matches at `v4.36.0` and `master`: Bruck–Chowla–Ryser theorem; none is the
  target theorem.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
- TauCetiProject/TauCeti TauCeti/LinearAlgebra/Matrix/Permanent/Ryser.lean (66 lines, 0 banned tokens; Matrix.permanent_eq_sum_powerset and permanent_eq_sum_powerset_compl over CommRing)
- TauCetiProject/TauCeti TauCeti/Computability/AlgebraicCircuit/Permanent.lean (165 lines, 0 banned tokens; imports Permanent.Ryser and uses Ryser's formula)

This certification is of the locked Challenge statements via our own Solution;
it is not a claim of novelty or priority, and the external overlaps above
substantially predate this work.

## References

- The project brief attributes the theorem to the named author/year in the
  Challenge docstring; bibliographic details were not independently verified in
  this workspace.
