# Mathlib upstream facts - Becker-Stark / Shafer-Fink / Lazarevic inequalities

**Facts only. This is not PR text.** A human must write any Mathlib PR, review,
or Zulip prose and make any attribution or placement decision.

Collected 2026-12-29 via GitHub API (live absence gate recorded
2026-12-29T12:34:27Z).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches
  `["Stark–Heegner theorem", "Friendship theorem"]`; none is the target theorem.
- `mathlib4` open PRs and issues (`search/issues`): 8
  queries for this target, all-zero flag
  `true`.
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. The live gate's six-repository tree/code results and
  truncation flags are recorded below and in `VERIFICATION.json`.

## Live absence gate (2026-12-29T12:34:27Z)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and open-math-agents
are `truncated: true` in the recursive API; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `bf6a63fdaf00` (tree 9,599 blob paths, `truncated:false`): path hits `{"becker-stark-shafer-fink": 1}`; code search Becker=5, Stark=13, Shafer=0, Fink=3, Lazarevic=0, Lazarević=0.
- `TauCeti` head `400c973755de` (tree 53,248 blob paths, `truncated:true`): path hits `{"becker-stark-shafer-fink": 0}`; code search Becker=12, Stark=48, Shafer=1, Fink=25, Lazarevic=0, Lazarević=0.
- `lean-pool` head `a3e4cc573623` (tree 54,285 blob paths, `truncated:true`): path hits `{"becker-stark-shafer-fink": 1}`; code search Becker=1, Stark=14, Shafer=0, Fink=14, Lazarevic=0, Lazarević=1.
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `{"becker-stark-shafer-fink": 0}`; code search Becker=0, Stark=3, Shafer=0, Fink=114 (truncated), Lazarevic=0, Lazarević=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `{"becker-stark-shafer-fink": 0}`; code search Becker=0, Stark=0, Shafer=0, Fink=0, Lazarevic=0, Lazarević=0.
- `open-math-agents` head `0359f9890b05` (tree 51,027 blob paths, `truncated:true`): path hits `{"becker-stark-shafer-fink": 1}`; code search Becker=11, Stark=80, Shafer=0, Fink=132 (truncated), Lazarevic=0, Lazarević=0.

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- mathlib4: 1 tree path hit `Mathlib/Probability/Kernel/Category/SFinKer.lean` (substring `SFinKer`, unrelated); code search Becker=5 (all bibliography entries `Becker-Weispfenning1993` for Groebner bases), Stark=13 (author name Jalex Stark in file headers), Shafer=0, Fink=3 (substring `SFinKer`), Lazarevic=0, Lazarevic-accent=0 (all truncated=false); docs/1000.yaml at v4.36.0 and master matched 'Stark-Heegner theorem' (number theory) and 'Friendship theorem' (author Jalex Stark), both unrelated; 12 open PR/issue queries all total 0.
- TauCeti: 0 tree path hits; code search Becker=12, Stark=48 (Gross-Stark number theory, ClassNumberOne), Shafer=1 (Vovk-Gammerman-Shafer conformal prediction citation), Fink=25, Lazarevic=0, Lazarevic-accent=0 (all truncated=false); no sampled hit states the three inequalities; tree truncated=true.
- lean-pool: 1 tree path hit `LeanPool/FLTEichlerShimura/Theorems/Thm_ModularCurve_StarBank_starK.lean` (substring `starK`); code search Becker=1, Stark=14, Fink=14, Lazarevic=0, Lazarevic-accent=1 (truncated=false); DISCLOSED EXTERNAL OVERLAP: `LeanPool/ExtendedRiemannHypothesis/Pressure/Measure/Hyperbolic.lean` has `private theorem mul_cosh_le (hx : 0 <= x) : x^3 * cosh x <= sinh x^3`, an equivalent Lazarevic inequality, external (LeanPool, not mathlib4 or a mathlib4 PR), no proof text copied; tree truncated=true.
- math-proof/lemma: 0 tree path hits; code search Becker=0, Stark=3, Shafer=0, Fink=114 (truncated at 100; sampled hits are citations to Fink's Enumerative Combinatorics in WeightedSets files), Lazarevic=0, Lazarevic-accent=0 (all truncated=false); tree truncated=true.
- atlas-lean: 0 tree path hits; all 8 code searches total 0 (truncated=false); tree truncated=true.
- open-math-agents: 1 tree path hit `proofs/OeisA38552.starkHeegner_classNumberOne.lean` (Stark-Heegner class number one, unrelated); code search Becker=11, Stark=80 (Brumer-Stark conjecture, Stark-Heegner), Shafer=0, Fink=132 (truncated at 100), Lazarevic=0, Lazarevic-accent=0 (truncated=false); no sampled hit states the three inequalities; tree truncated=true.

## Formal declaration

Locked statement in `Challenge.lean`:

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

The theorem is the locked Challenge statement `becker_stark_shafer_fink`; helper
definitions are restated verbatim in `Solution/Analytic/Helpers.lean`
because the Solution cannot import `Challenge`. The proof is classical.

## Proof method (summary)

Lazarevic: set `lazF t = sinh t * cosh t^(-1/3) - t`; its derivative is positive for t > 0 after substituting `u = (cosh t)^(1/3)`, since the numerator factors as `(u^2-1)^2(2u^2+1)`; parity handles x < 0. Shafer-Fink: the lower bound is the Cusa-Huygens derivative cascade; for the upper bound `sfU'' < 0` on (0, pi/2) follows from `(2-pi) tan t + t < 0`, so `sfU'` is strictly decreasing; splitting on the sign of `sfU' t` gives `sfU t > 0`. Substitute `t = arcsin x`, `sin t = x`, `cos t = sqrt(1-x^2)`. Becker-Stark: prove strict Redheffer (`(pi^2-w^2)/(pi^2+w^2) < sin w / w`) by the seven-term Taylor remainder cascade split at pi/2; then `bsQ x = (pi^2-4x^2) tan x / x` has `bsQ' x < 0` via Redheffer at `w = 2x`, hence is strictly antitone; endpoint limits pi^2 (at 0+) and 8 (at pi/2-) bracket `bsQ x` in (8, pi^2).

Solution modules:

- `Solution/Analytic/BeckerStark.lean` (25 lines)
- `Solution/Analytic/BeckerStarkDeriv.lean` (111 lines)
- `Solution/Analytic/BeckerStarkLimits.lean` (160 lines)
- `Solution/Analytic/Cusa.lean` (117 lines)
- `Solution/Analytic/Helpers.lean` (46 lines)
- `Solution/Analytic/Lazarevic.lean` (167 lines)
- `Solution/Analytic/Main.lean` (25 lines)
- `Solution/Analytic/Redheffer.lean` (14 lines)
- `Solution/Analytic/RedhefferLeft.lean` (74 lines)
- `Solution/Analytic/RedhefferRight.lean` (170 lines)
- `Solution/Analytic/RedhefferTaylor.lean` (130 lines)
- `Solution/Analytic/ShaferFink.lean` (210 lines)
- `Solution.lean` (12 lines)

## CI facts

- Certified at commit `6fbf364a4df3c879186a3b1a0173f560aa058109` by run <https://github.com/dp1x/frontier/actions/runs/52528902409>.
- Reject-sorry smoke run: dispatch 52521160361 (<https://github.com/dp1x/frontier/actions/runs/52521160361>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,278 (build log)
- comparator Solution build jobs: 18,275 (comparator log)
- lean4lean checked declarations: 28,096
- con-leche accepted declarations: 28,095
- con-ron accepted declarations: 28,095
- build log warning lines: 17
- comparator log warning lines: 17
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, Solution modules, `Solution.lean`), the intentional
  `Challenge.lean` `sorry`, and any linter style or unused-variable notice; no
  proof-logic warnings or deprecated-lemma warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external overlaps are disclosed above.
