# Mathlib upstream facts — Ky Fan's inequality (1950) and Wang–Wang's lower bound (1984) with equality cases

**Facts only. This is not PR text.** A human must write any Mathlib PR, review, or
Zulip prose and make any attribution or placement decision.

Collected 2026-12-27 via `gh api` / `curl` (no web search tool).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches (none);
  no target theorem entry.
- `mathlib4` open PRs and issues (`search/issues`): 4 queries for this
  target, all-zero flag `false` (except the disclosed unrelated
  open PR #41477 matching the broad "Ky Fan" phrase; it is a Hilbert-Schmidt
  inner product/norm PR, not the scalar inequality).
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. The live gate's six-repository tree/code results and
  truncation flags are recorded below and in `VERIFICATION.json`.

## Live absence gate (2026-12-27T20:53:56Z)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and open-math-agents
are `truncated: true` in the recursive API; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `edb16c160bec` (tree 9,598 blob paths, `truncated: false`): path hits {'kyfan': 0}; code search `KyFan`=0, `Ky Fan`=0.
- `TauCeti` head `cfcbe3fbcc2f` (tree 53,036 blob paths, `truncated: true`): path hits {'kyfan': 9}; code search `KyFan`=52.
- `lean-pool` head `46a610aed8f0` (tree 54,320 blob paths, `truncated: true`): path hits {'kyfan': 15}; code search `KyFan`=203 (truncated).
- `lemma` head `0ad2c2673cc5` (tree 38,549 blob paths, `truncated: true`): path hits {'kyfan': 1}; code search `KyFan`=7.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'kyfan': 0}; code search `KyFan`=0.
- `open-math-agents` head `5d5e326dab61` (tree 54,646 blob paths, `truncated: true`): path hits {'kyfan': 0}; code search `KyFan`=8.

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- mathlib4: tree path hits 0, code search KyFan 0 and "Ky Fan" 0 (truncated=false); docs/1000.yaml v4.36.0 and master contain 0 raw/title matches for KyFan/Ky Fan forms. Open PR #41477 (Hilbert-Schmidt inner product and norm) matched the broad open-PR search for "Ky Fan" but its body is about linear-map Hilbert-Schmidt norm, not the 1950 scalar mean inequality.
- TauCetiProject/TauCeti: 9 tree path hits are Ky Fan matrix/operator-norm/eigenvalue/seminorm files under Analysis/InnerProductSpace, Analysis/Matrix/Eigenvalues, Analysis/OperatorIdeal (e.g. TauCeti/Analysis/InnerProductSpace/KyFan.lean, Spectral/KyFan/Gap.lean, UnitarilyInvariantSeminorm/KyFan.lean). Code search returned 52 files in the same Ky Fan norm/operator-ideal domain. None states the scalar H(x)/H(1-x) <= G/G' <= A/A' inequality.
- LeanPool/lean-pool: 15 tree path hits are DavisKahan Ky Fan norm/operator-ideal/double-angle files (e.g. LeanPool/DavisKahan/DavisKahan/Sources/DavisKahan1970/Ideals/KyFanNorm.lean, SharpKyFan.lean); code search returned 203 hits, truncated at the first 100 returned items (items_truncated=true), all inspected sample paths are Ky Fan norm/operator-ideal files. Truncated retrieval is not proof of absence; no scalar mean inequality found in paths/analyzed files.
- math-proof/lemma: 1 tree path hit (Def/Analysis/InnerProductSpace/KyFan.lean) and 7 code-search hits are the Ky Fan eigenvalue inequality of Weyl type (Theorem/Analysis/InnerProductSpace/KyFan.lean: source Ky Fan, On a theorem of Weyl concerning eigenvalues of linear transformations, PNAS 1949; theorem ky_fan_eigenvalue_sum_le). Matrix eigenvalue result, not the 1950 scalar means inequality.
- facebookresearch/atlas-lean: tree path hits 0, code search KyFan 0 (truncated=false).
- lefttosolve2/open-math-agents: 8 code-search hits (truncated=false): statements/proofs mo-35695 = Ky Fan metric on probability space (kyFan metric); mo-402314 = Ky Fan variational principle/eigenvalue-sum subadditivity; mo-89880 = Ky Fan bound for top two eigenvalues; mo-199408 and two VCDimConvex proofs = Ky Fan mod-2 parity lemma / combinatorial Borsuk-Ulam. All are distinct from the scalar harmonic/geometric/arithmetic mean inequality.

## Formal declaration

Locked statement in `Challenge.lean`:

```lean
import Mathlib

/-- Arithmetic mean on `Fin n`. -/
noncomputable def kfA {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Geometric mean on `Fin n`. -/
noncomputable def kfG {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹)

/-- Harmonic mean on `Fin n`. -/
noncomputable def kfH {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ) / ∑ i : Fin n, (x i)⁻¹

/-- **Ky Fan's inequality (1950) and Wang–Wang's lower bound (1984)** with exact equality
    characterizations: for `n ≥ 1` and `xᵢ ∈ (0, 1/2]`,
    `H(x)/H(1-x) ≤ G(x)/G(1-x) ≤ A(x)/A(1-x)`,
    with equality on either side iff all `xᵢ` are equal. -/
theorem ky_fan_wang_wang {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 / 2) :
    let y : Fin n → ℝ := fun i => 1 - x i
    (kfG x / kfG y ≤ kfA x / kfA y) ∧
    (kfG x / kfG y = kfA x / kfA y ↔ ∀ i j : Fin n, x i = x j) ∧
    (kfH x / kfH y ≤ kfG x / kfG y) ∧
    (kfH x / kfH y = kfG x / kfG y ↔ ∀ i j : Fin n, x i = x j) := by
  sorry
```

The theorem is the locked Challenge statement `ky_fan_wang_wang`; helper definitions `kfA`, `kfG`, `kfH` are restated verbatim in `Solution/KyFan/Helpers.lean` because the Solution cannot import `Challenge`. The proof is classical.

## Proof method (summary)

restates root `kfA`, `kfG`, `kfH` and proves `kfA_one_sub`, positivity of `kfG`/`kfA`, `kfG_div`, and `kfG_const` (geometric mean of a positive constant); assembles the upper inequality/equality and lower inequality/equality into `ky_fan_wang_wang_aux`.

## CI facts

- Certified at commit `e3401678e10d7a7256ba5f09346c1e99bb97d8d6` by run <https://github.com/dp1x/frontier/actions/runs/52173070302>.
- Reject-sorry smoke run: dispatch 52169968329 (<https://github.com/dp1x/frontier/actions/runs/52169968329>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,268 (build log)
- comparator Solution build jobs: 18,265 (comparator log)
- lean4lean checked declarations: 27,525
- con-leche accepted declarations: 27,524
- con-ron accepted declarations: 27,524
- build log warning lines: 10
- comparator log warning lines: 10
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, Solution modules, `Solution.lean`), the intentional
  `Challenge.lean` `sorry`, and any linter style or unused-variable notice; no
  proof-logic warnings or deprecated-lemma warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external overlaps are disclosed above.
