# Becker-Stark (1978), Shafer-Fink (1966/1995), and Lazarevic (1970) analytic inequalities (Lean 4 kernel-verified)

Flagship Lean project certifying the locked Challenge statement for Becker-Stark / Shafer-Fink / Lazarevic inequalities
(`becker_stark_shafer_fink`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

```lean
import Mathlib

/-- **Becker–Stark (1978), Shafer–Fink (1966/1995), and Lazarević (1970) inequalities:**
    1. Becker–Stark: `8 / (π^2 - 4 x^2) < tan x / x < π^2 / (π^2 - 4 x^2)` on `(0, π/2)`.
    2. Shafer–Fink: `3 x / (2 + √(1 - x^2)) < arcsin x < π x / (2 + √(1 - x^2))` on `(0, 1)`.
    3. Lazarević: `(cosh x)^(1/3) < sinh x / x` for all `x ≠ 0`. -/
theorem becker_stark_shafer_fink :
    (∀ x ∈ Set.Ioo 0 (Real.pi / 2),
      8 / (Real.pi ^ 2 - 4 * x ^ 2) < Real.tan x / x ∧
      Real.tan x / x < Real.pi ^ 2 / (Real.pi ^ 2 - 4 * x ^ 2)) ∧
    (∀ x ∈ Set.Ioo 0 1,
      3 * x / (2 + Real.sqrt (1 - x ^ 2)) < Real.arcsin x ∧
      Real.arcsin x < Real.pi * x / (2 + Real.sqrt (1 - x ^ 2))) ∧
    (∀ x : ℝ, x ≠ 0 → (Real.cosh x) ^ ((1 : ℝ) / 3) < Real.sinh x / x) := by
  sorry
```

## Proof architecture

All Solution modules are at most 220 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`). The theorem is the locked Challenge statement
`becker_stark_shafer_fink`; helper definitions are restated verbatim in
`Solution/Analytic/Helpers.lean` because the Solution cannot import
`Challenge`. The proof is classical; its exported axioms are exactly `propext`,
`Classical.choice`, and `Quot.sound`.

- `Solution/Analytic/BeckerStark.lean` (25 lines): assembles the two Becker-Stark inequalities from `bsQ_gt_eight` and `bsQ_lt_pi_sq`.
- `Solution/Analytic/BeckerStarkDeriv.lean` (111 lines): defines `bsQ x = (pi^2 - 4x^2) * tan x / x`, computes `bsQ'`, and proves strict antitonicity of `bsQ` on `(0, pi/2)` using `redheffer_lt` at `2x`.
- `Solution/Analytic/BeckerStarkLimits.lean` (160 lines): endpoint limits `bsQ t -> pi^2` as `t -> 0+` and `bsQ (pi/2 - y) -> 8` as `y -> 0+`; monotonicity yields `8 < bsQ x < pi^2` and the Becker-Stark bounds.
- `Solution/Analytic/Cusa.lean` (117 lines): the three-step derivative cascade for Cusa-Huygens: `(2 + cos t) * t - 3 * sin t > 0` on `(0, pi/2)`.
- `Solution/Analytic/Helpers.lean` (46 lines): monotonicity-from-derivative helpers (`strictMonoOn_of_hasDerivAt_pos`, `nonneg_Ici_of_deriv_nonneg`) and positive-denominator strict division comparison.
- `Solution/Analytic/Lazarevic.lean` (167 lines): defines `lazF t = sinh t * cosh t^(-1/3) - t`, computes its derivative, proves positivity through `u = (cosh x)^(1/3)` and the factorisation `(u^2 - 1)^2 (2u^2 + 1)`, and extends to all `x != 0` by parity.
- `Solution/Analytic/Main.lean` (25 lines): assembles Becker-Stark, Shafer-Fink, and Lazarevic into `becker_stark_shafer_fink_aux`.
- `Solution/Analytic/Redheffer.lean` (14 lines): combines the two half-interval results into `redheffer_lt`.
- `Solution/Analytic/RedhefferLeft.lean` (74 lines): strict Redheffer inequality on `(0, pi/2]` via the seven-term Taylor bound and the `u = x^2` polynomial factorisation.
- `Solution/Analytic/RedhefferRight.lean` (170 lines): strict Redheffer inequality on `[pi/2, pi)` via `y = pi - x` and the 3-term / 6-term Taylor split.
- `Solution/Analytic/RedhefferTaylor.lean` (130 lines): seven-term Taylor remainder sign cascade (`rC1` to `rS3`) giving `x - x^3/6 + x^5/120 - x^7/5040 <= sin x` for `x >= 0`.
- `Solution/Analytic/ShaferFink.lean` (210 lines): defines `sfU`, `sfU'`, `sfU''`, `sfV`; proves `sfU'' < 0` on `(0, pi/2)`, hence `sfU'` strictly decreasing and `sfU > 0`; substitutes `t = arcsin x` and `cos t = sqrt (1 - x^2)` to obtain Shafer-Fink.
- `Solution.lean` (12 lines): root-namespace wrapper matching `Challenge.lean`.

Lazarevic: set `lazF t = sinh t * cosh t^(-1/3) - t`; its derivative is positive for t > 0 after substituting `u = (cosh t)^(1/3)`, since the numerator factors as `(u^2-1)^2(2u^2+1)`; parity handles x < 0. Shafer-Fink: the lower bound is the Cusa-Huygens derivative cascade; for the upper bound `sfU'' < 0` on (0, pi/2) follows from `(2-pi) tan t + t < 0`, so `sfU'` is strictly decreasing; splitting on the sign of `sfU' t` gives `sfU t > 0`. Substitute `t = arcsin x`, `sin t = x`, `cos t = sqrt(1-x^2)`. Becker-Stark: prove strict Redheffer (`(pi^2-w^2)/(pi^2+w^2) < sin w / w`) by the seven-term Taylor remainder cascade split at pi/2; then `bsQ x = (pi^2-4x^2) tan x / x` has `bsQ' x < 0` via Redheffer at `w = 2x`, hence is strictly antitone; endpoint limits pi^2 (at 0+) and 8 (at pi/2-) bracket `bsQ x` in (8, pi^2).

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52528902409> certifies commit `6fbf364a4df3c879186a3b1a0173f560aa058109` on `feat/math-firehose`:

- lake build jobs: 18,278 (build log)
- comparator Solution build jobs: 18,275 (comparator log)
- lean4lean checked declarations: 28,096
- con-leche accepted declarations: 28,095
- con-ron accepted declarations: 28,095
- build log warning lines: 17
- comparator log warning lines: 17
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices for
  umbrella `Mathlib` imports (`Challenge.lean`, Solution modules, `Solution.lean`),
  the intentional `Challenge.lean` `sorry` declaration, and any linter style or
  unused-variable notices (build/comparator logs each have 17 and
  17 warning lines respectively; no proof-logic warnings or
  deprecated-lemma warnings).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-becker-stark-shafer-fink.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke dispatch is 52521160361 (<https://github.com/dp1x/frontier/actions/runs/52521160361>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`.

## Live absence gate (2026-12-29T12:34:27Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. tree and code_search truncated flags recorded; truncated retrieval is not proof of absence

- `mathlib4` head `bf6a63fdaf00` (tree 9,599 blob paths, `truncated:false`): path hits `{"becker-stark-shafer-fink": 1}`; code search Becker=5, Stark=13, Shafer=0, Fink=3, Lazarevic=0, Lazarević=0.
- `TauCeti` head `400c973755de` (tree 53,248 blob paths, `truncated:true`): path hits `{"becker-stark-shafer-fink": 0}`; code search Becker=12, Stark=48, Shafer=1, Fink=25, Lazarevic=0, Lazarević=0.
- `lean-pool` head `a3e4cc573623` (tree 54,285 blob paths, `truncated:true`): path hits `{"becker-stark-shafer-fink": 1}`; code search Becker=1, Stark=14, Shafer=0, Fink=14, Lazarevic=0, Lazarević=1.
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `{"becker-stark-shafer-fink": 0}`; code search Becker=0, Stark=3, Shafer=0, Fink=114 (truncated), Lazarevic=0, Lazarević=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `{"becker-stark-shafer-fink": 0}`; code search Becker=0, Stark=0, Shafer=0, Fink=0, Lazarevic=0, Lazarević=0.
- `open-math-agents` head `0359f9890b05` (tree 51,027 blob paths, `truncated:true`): path hits `{"becker-stark-shafer-fink": 1}`; code search Becker=11, Stark=80, Shafer=0, Fink=132 (truncated), Lazarevic=0, Lazarević=0.
- `docs/1000.yaml` matches at `v4.36.0` and `master`: ["Stark–Heegner theorem", "Friendship theorem"]; none is the
  target theorem.
- `mathlib4` open PR/issue queries: 8;
  all-zero flag: `true`.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
  - mathlib4: 1 tree path hit `Mathlib/Probability/Kernel/Category/SFinKer.lean` (substring `SFinKer`, unrelated); code search Becker=5 (all bibliography entries `Becker-Weispfenning1993` for Groebner bases), Stark=13 (author name Jalex Stark in file headers), Shafer=0, Fink=3 (substring `SFinKer`), Lazarevic=0, Lazarevic-accent=0 (all truncated=false); docs/1000.yaml at v4.36.0 and master matched 'Stark-Heegner theorem' (number theory) and 'Friendship theorem' (author Jalex Stark), both unrelated; 12 open PR/issue queries all total 0.
  - TauCeti: 0 tree path hits; code search Becker=12, Stark=48 (Gross-Stark number theory, ClassNumberOne), Shafer=1 (Vovk-Gammerman-Shafer conformal prediction citation), Fink=25, Lazarevic=0, Lazarevic-accent=0 (all truncated=false); no sampled hit states the three inequalities; tree truncated=true.
  - lean-pool: 1 tree path hit `LeanPool/FLTEichlerShimura/Theorems/Thm_ModularCurve_StarBank_starK.lean` (substring `starK`); code search Becker=1, Stark=14, Fink=14, Lazarevic=0, Lazarevic-accent=1 (truncated=false); DISCLOSED EXTERNAL OVERLAP: `LeanPool/ExtendedRiemannHypothesis/Pressure/Measure/Hyperbolic.lean` has `private theorem mul_cosh_le (hx : 0 <= x) : x^3 * cosh x <= sinh x^3`, an equivalent Lazarevic inequality, external (LeanPool, not mathlib4 or a mathlib4 PR), no proof text copied; tree truncated=true.
  - math-proof/lemma: 0 tree path hits; code search Becker=0, Stark=3, Shafer=0, Fink=114 (truncated at 100; sampled hits are citations to Fink's Enumerative Combinatorics in WeightedSets files), Lazarevic=0, Lazarevic-accent=0 (all truncated=false); tree truncated=true.
  - atlas-lean: 0 tree path hits; all 8 code searches total 0 (truncated=false); tree truncated=true.
  - open-math-agents: 1 tree path hit `proofs/OeisA38552.starkHeegner_classNumberOne.lean` (Stark-Heegner class number one, unrelated); code search Becker=11, Stark=80 (Brumer-Stark conjecture, Stark-Heegner), Shafer=0, Fink=132 (truncated at 100), Lazarevic=0, Lazarevic-accent=0 (truncated=false); no sampled hit states the three inequalities; tree truncated=true.

This certification is of the locked Challenge statement via our own Solution;
it is not a claim of novelty or priority, and external overlaps are disclosed
above. External material was used only as overlap disclosure and was not copied.
