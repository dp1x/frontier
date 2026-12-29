# Seiffert's mean inequality chain (1993): G < L < P < A < T < Q (Lean 4 kernel-verified)

Flagship Lean project certifying the locked Challenge statement for Seiffert's mean inequality chain (1993)
(`seiffert_mean_chain`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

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

## Proof architecture

All Solution modules are at most 220 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`). The theorem is the locked Challenge statement
`seiffert_mean_chain`; helper definitions are restated verbatim in
`Solution/Seiffert/Helpers.lean` because the Solution cannot import
`Challenge`. The proof is classical; its exported axioms are exactly `propext`,
`Classical.choice`, and `Quot.sound`.

- `Solution/Seiffert/Helpers.lean` (29 lines): restates root `smG`, `smL`, `smP`, `smA`, `smT`, `smQ`; monotonicity-from-derivative helper and positive-denominator division comparison.
- `Solution/Seiffert/Main.lean` (138 lines): substitutes `A = (a+b)/2` and `x = (b-a)/(b+a)`, rewrites all six means in terms of `A` and `x`, and chains the five one-dimensional inequalities into `seiffert_mean_chain_aux`.
- `Solution/Seiffert/OneDLog.lean` (212 lines): defines `ldiff x = log (1 + x) - log (1 - x)` and proves the two log/arcsin one-dimensional inequalities `f1` and `f2` on `(0, 1)`.
- `Solution/Seiffert/OneDTrig.lean` (139 lines): proves the two inverse-trig one-dimensional inequalities `f3` (`x < arcsin x`) and `f5` (`x / sqrt (1 + x^2) < arctan x`) on `(0, 1)`.
- `Solution.lean` (10 lines): root-namespace wrapper matching `Challenge.lean`.

Write a = A(1-x), b = A(1+x) with A = (a+b)/2 > 0 and x = (b-a)/(b+a) in (0,1). Then all six means factor as A times functions of x: sqrt(1-x^2), 2x/(log(1+x)-log(1-x)), x/arcsin x, 1, x/arctan x, sqrt(1+x^2). The five strict comparisons reduce to: log(1+x)-log(1-x) < 2x/sqrt(1-x^2); 2 arcsin x < log(1+x)-log(1-x); x < arcsin x; arctan x < x; x/sqrt(1+x^2) < arctan x. Each is proved on (0,1) (or via `Real.arctan_lt_self`) by showing the derivative of the difference is positive and using strict monotonicity from the value 0 at x = 0.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52529903715> certifies commit `dfe495ada5c8cc36f8f53b72e698f0a764395a86` on `feat/math-firehose`:

- lake build jobs: 18,262 (build log)
- comparator Solution build jobs: 18,259 (comparator log)
- lean4lean checked declarations: 30,159
- con-leche accepted declarations: 30,158
- con-ron accepted declarations: 30,158
- build log warning lines: 19
- comparator log warning lines: 19
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices for
  umbrella `Mathlib` imports (`Challenge.lean`, Solution modules, `Solution.lean`),
  the intentional `Challenge.lean` `sorry` declaration, and any linter style or
  unused-variable notices (build/comparator logs each have 19 and
  19 warning lines respectively; no proof-logic warnings or
  deprecated-lemma warnings).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-seiffert-mean-chain.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke dispatch is 52521155421 (<https://github.com/dp1x/frontier/actions/runs/52521155421>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`.

## Live absence gate (2026-12-29T12:34:27Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. tree and code_search truncated flags recorded; truncated retrieval is not proof of absence

- `mathlib4` head `bf6a63fdaf00` (tree 9,599 blob paths, `truncated:false`): path hits `{"seiffert-mean-chain": 0}`; code search Seiffert=0.
- `TauCeti` head `400c973755de` (tree 53,248 blob paths, `truncated:true`): path hits `{"seiffert-mean-chain": 0}`; code search Seiffert=0.
- `lean-pool` head `a3e4cc573623` (tree 54,285 blob paths, `truncated:true`): path hits `{"seiffert-mean-chain": 0}`; code search Seiffert=0.
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `{"seiffert-mean-chain": 0}`; code search Seiffert=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `{"seiffert-mean-chain": 0}`; code search Seiffert=0.
- `open-math-agents` head `0359f9890b05` (tree 51,027 blob paths, `truncated:true`): path hits `{"seiffert-mean-chain": 0}`; code search Seiffert=0.
- `docs/1000.yaml` matches at `v4.36.0` and `master`: []; none is the
  target theorem.
- `mathlib4` open PR/issue queries: 2;
  all-zero flag: `true`.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
  - mathlib4: 0 tree path hits for Seiffert (tree truncated=false); code search Seiffert=0 (truncated=false); docs/1000.yaml at v4.36.0 and master 0 matches; 2 open PR/issue queries (is:pr is:open, is:issue) both total 0.
  - TauCeti: 0 tree path hits; code search Seiffert=0 (truncated=false); tree truncated=true (53248 blob paths returned; truncated retrieval is not proof of absence).
  - lean-pool: 0 tree path hits; code search Seiffert=0 (truncated=false); tree truncated=true.
  - math-proof/lemma: 0 tree path hits; code search Seiffert=0 (truncated=false); tree truncated=true.
  - atlas-lean: 0 tree path hits; code search Seiffert=0 (truncated=false); tree truncated=true.
  - open-math-agents: 0 tree path hits; code search Seiffert=0 (truncated=false); tree truncated=true. No external overlap found; truncated trees are not proof of absence.

This certification is of the locked Challenge statement via our own Solution;
it is not a claim of novelty or priority, and external overlaps are disclosed
above. External material was used only as overlap disclosure and was not copied.
