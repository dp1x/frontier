# Mathlib upstream facts - Seiffert's mean inequality chain (1993)

**Facts only. This is not PR text.** A human must write any Mathlib PR, review,
or Zulip prose and make any attribution or placement decision.

Collected 2026-12-29 via GitHub API (live absence gate recorded
2026-12-29T12:34:27Z).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches
  `[]`; none is the target theorem.
- `mathlib4` open PRs and issues (`search/issues`): 2
  queries for this target, all-zero flag
  `true`.
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. The live gate's six-repository tree/code results and
  truncation flags are recorded below and in `VERIFICATION.json`.

## Live absence gate (2026-12-29T12:34:27Z)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and open-math-agents
are `truncated: true` in the recursive API; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `bf6a63fdaf00` (tree 9,599 blob paths, `truncated:false`): path hits `{"seiffert-mean-chain": 0}`; code search Seiffert=0.
- `TauCeti` head `400c973755de` (tree 53,248 blob paths, `truncated:true`): path hits `{"seiffert-mean-chain": 0}`; code search Seiffert=0.
- `lean-pool` head `a3e4cc573623` (tree 54,285 blob paths, `truncated:true`): path hits `{"seiffert-mean-chain": 0}`; code search Seiffert=0.
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `{"seiffert-mean-chain": 0}`; code search Seiffert=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `{"seiffert-mean-chain": 0}`; code search Seiffert=0.
- `open-math-agents` head `0359f9890b05` (tree 51,027 blob paths, `truncated:true`): path hits `{"seiffert-mean-chain": 0}`; code search Seiffert=0.

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- mathlib4: 0 tree path hits for Seiffert (tree truncated=false); code search Seiffert=0 (truncated=false); docs/1000.yaml at v4.36.0 and master 0 matches; 2 open PR/issue queries (is:pr is:open, is:issue) both total 0.
- TauCeti: 0 tree path hits; code search Seiffert=0 (truncated=false); tree truncated=true (53248 blob paths returned; truncated retrieval is not proof of absence).
- lean-pool: 0 tree path hits; code search Seiffert=0 (truncated=false); tree truncated=true.
- math-proof/lemma: 0 tree path hits; code search Seiffert=0 (truncated=false); tree truncated=true.
- atlas-lean: 0 tree path hits; code search Seiffert=0 (truncated=false); tree truncated=true.
- open-math-agents: 0 tree path hits; code search Seiffert=0 (truncated=false); tree truncated=true. No external overlap found; truncated trees are not proof of absence.

## Formal declaration

Locked statement in `Challenge.lean`:

```lean
import Mathlib

noncomputable def smG (a b : ℝ) : ℝ := Real.sqrt (a * b)
noncomputable def smL (a b : ℝ) : ℝ := (b - a) / (Real.log b - Real.log a)
noncomputable def smP (a b : ℝ) : ℝ := (b - a) / (2 * Real.arcsin ((b - a) / (b + a)))
noncomputable def smA (a b : ℝ) : ℝ := (a + b) / 2
noncomputable def smT (a b : ℝ) : ℝ := (b - a) / (2 * Real.arctan ((b - a) / (b + a)))
noncomputable def smQ (a b : ℝ) : ℝ := Real.sqrt ((a ^ 2 + b ^ 2) / 2)

/-- **Seiffert's mean inequality chain (1993):** for all `0 < a < b`,
    `G(a,b) < L(a,b) < P(a,b) < A(a,b) < T(a,b) < Q(a,b)`. -/
theorem seiffert_mean_chain {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    smG a b < smL a b ∧
    smL a b < smP a b ∧
    smP a b < smA a b ∧
    smA a b < smT a b ∧
    smT a b < smQ a b := by
  sorry
```

The theorem is the locked Challenge statement `seiffert_mean_chain`; helper
definitions are restated verbatim in `Solution/Seiffert/Helpers.lean`
because the Solution cannot import `Challenge`. The proof is classical.

## Proof method (summary)

Write a = A(1-x), b = A(1+x) with A = (a+b)/2 > 0 and x = (b-a)/(b+a) in (0,1). Then all six means factor as A times functions of x: sqrt(1-x^2), 2x/(log(1+x)-log(1-x)), x/arcsin x, 1, x/arctan x, sqrt(1+x^2). The five strict comparisons reduce to: log(1+x)-log(1-x) < 2x/sqrt(1-x^2); 2 arcsin x < log(1+x)-log(1-x); x < arcsin x; arctan x < x; x/sqrt(1+x^2) < arctan x. Each is proved on (0,1) (or via `Real.arctan_lt_self`) by showing the derivative of the difference is positive and using strict monotonicity from the value 0 at x = 0.

Solution modules:

- `Solution/Seiffert/Helpers.lean` (29 lines)
- `Solution/Seiffert/Main.lean` (138 lines)
- `Solution/Seiffert/OneDLog.lean` (212 lines)
- `Solution/Seiffert/OneDTrig.lean` (139 lines)
- `Solution.lean` (10 lines)

## CI facts

- Certified at commit `dfe495ada5c8cc36f8f53b72e698f0a764395a86` by run <https://github.com/dp1x/frontier/actions/runs/52529903715>.
- Reject-sorry smoke run: dispatch 52521155421 (<https://github.com/dp1x/frontier/actions/runs/52521155421>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,262 (build log)
- comparator Solution build jobs: 18,259 (comparator log)
- lean4lean checked declarations: 30,159
- con-leche accepted declarations: 30,158
- con-ron accepted declarations: 30,158
- build log warning lines: 19
- comparator log warning lines: 19
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, Solution modules, `Solution.lean`), the intentional
  `Challenge.lean` `sorry`, and any linter style or unused-variable notice; no
  proof-logic warnings or deprecated-lemma warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external overlaps are disclosed above.
