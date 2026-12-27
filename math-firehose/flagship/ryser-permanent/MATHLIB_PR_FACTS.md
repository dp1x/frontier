# Mathlib upstream facts — Ryser's permanent formula

**Facts only. This is not PR text.** A human must write any Mathlib PR, review, or
Zulip prose and make any attribution or placement decision.

Collected 2026-12-27 via `gh api` / `curl` (no web search tool).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches Bruck–Chowla–Ryser theorem;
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

- `mathlib4` head `3b6ff0bc4f55` (tree 9,596 blob paths, `truncated: false`): path hits {'ryser': 0, 'permanent': 1}; code search `Ryser permanent`=0, `Matrix.permanent`=2.
- `TauCeti` head `28c6021624fd` (tree 53,055 blob paths, `truncated: true`): path hits {'ryser': 3, 'permanent': 3}; code search `Ryser permanent`=2.
- `lean-pool` head `e022ef93dcde` (tree 54,307 blob paths, `truncated: true`): path hits {'ryser': 0, 'permanent': 1}; code search `Ryser permanent`=0.
- `lemma` head `cbe7b5551e5a` (tree 38,880 blob paths, `truncated: true`): path hits {'ryser': 2, 'permanent': 2}; code search `Ryser permanent`=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'ryser': 0, 'permanent': 0}; code search `Ryser permanent`=0.
- `open-math-agents` head `ba960a86ed4c` (tree 55,488 blob paths, `truncated: true`): path hits {'ryser': 2, 'permanent': 17}; code search `Ryser permanent`=19.

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- TauCetiProject/TauCeti TauCeti/LinearAlgebra/Matrix/Permanent/Ryser.lean (66 lines, 0 banned tokens; Matrix.permanent_eq_sum_powerset and permanent_eq_sum_powerset_compl over CommRing)
- TauCetiProject/TauCeti TauCeti/Computability/AlgebraicCircuit/Permanent.lean (165 lines, 0 banned tokens; imports Permanent.Ryser and uses Ryser's formula)

## Formal declaration

Locked statement in `Challenge.lean`:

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

The theorem holds for all n : Nat (including n = 0) and all commutative rings R; the proof does not assume a field or characteristic zero.

## Proof method (summary)

proves the powerset inclusion-exclusion identity `sum_powerset_neg_one_pow` by induction, evaluates the fixed-function subset sum `inner_sum_eq_indicator` via the bijection `T ↦ univ.image f ∪ T` and cardinal arithmetic, rewrites `A.permanent` using `Matrix.permanent_transpose` to align the argument order, expands the product of row sums with `Finset.sum_prod_piFinset`, swaps the sums with `Finset.sum_comm`, and identifies the surviving functions as bijections/permutations via `Equiv.ofBijective`.

## CI facts

- Certified at commit `841f4e8263dc26b80c772ab80ae1da68c294b0e2` by run <https://github.com/dp1x/frontier/actions/runs/52125426578>.
- Reject-sorry smoke run: dispatch 52123605820 (<https://github.com/dp1x/frontier/actions/runs/52123605820>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,256 (build log)
- comparator Solution build jobs: 18,253 (comparator log)
- lean4lean checked declarations: 5,967
- con-leche accepted declarations: 5,966
- con-ron accepted declarations: 5,966
- build log warning lines: 5
- comparator log warning lines: 5
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, `Solution/RyserPermanent/Main.lean`) plus the intentional
  `Challenge.lean` `sorry`; no proof-logic warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external TauCeti/LeanPool overlaps are disclosed above.
