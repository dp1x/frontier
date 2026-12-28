# Classic trigonometric inequality quintet: Cusa–Huygens, Mitrinović–Adamović, Wilker, Huygens, and Redheffer (Lean 4 kernel-verified)

Flagship Lean project certifying the locked Challenge statement for Classic trigonometric inequality quintet
(`classic_trig_inequalities`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

```lean
import Mathlib

/-- **Classic trigonometric inequality quintet:**
    1. Cusa–Huygens (1450/1654): `sin x / x < (2 + cos x) / 3` on `(0, π/2)`.
    2. Mitrinović–Adamović (1970): `(cos x)^(1/3) < sin x / x` on `(0, π/2)`.
    3. Wilker (1989, *Amer. Math. Monthly* 96): `2 < (sin x / x)^2 + tan x / x` on `(0, π/2)`.
    4. Huygens (1654): `3 < 2 * (sin x / x) + tan x / x` on `(0, π/2)`.
    5. Redheffer (1969, *Amer. Math. Monthly* 76): `(π^2 - x^2)/(π^2 + x^2) ≤ sin x / x` on `(0, π)`. -/
theorem classic_trig_inequalities :
    (∀ x ∈ Set.Ioo 0 (Real.pi / 2), Real.sin x / x < (2 + Real.cos x) / 3) ∧
    (∀ x ∈ Set.Ioo 0 (Real.pi / 2), (Real.cos x) ^ ((1 : ℝ) / 3) < Real.sin x / x) ∧
    (∀ x ∈ Set.Ioo 0 (Real.pi / 2), 2 < (Real.sin x / x) ^ 2 + Real.tan x / x) ∧
    (∀ x ∈ Set.Ioo 0 (Real.pi / 2), 3 < 2 * (Real.sin x / x) + Real.tan x / x) ∧
    (∀ x ∈ Set.Ioo 0 Real.pi,
      (Real.pi ^ 2 - x ^ 2) / (Real.pi ^ 2 + x ^ 2) ≤ Real.sin x / x) := by
  sorry
```

## Proof architecture

All Solution modules are at most 220 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`). The theorem is the locked Challenge statement
`classic_trig_inequalities`; helper definitions are restated verbatim in
`Solution/TrigClassic/Helpers.lean` because the Solution cannot import
`Challenge`. The proof is classical; its exported axioms are exactly `propext`,
`Classical.choice`, and `Quot.sound`.

- `Solution/TrigClassic/Case1.lean` (74 lines): proves the Redheffer inequality on the left half `(0, π/2]`.
- `Solution/TrigClassic/Case2.lean` (169 lines): proves the Redheffer inequality on the right half `[π/2, π)` using `y = π - x` and the Taylor cascade.
- `Solution/TrigClassic/Cusa.lean` (117 lines): defines the derivative cascade `cusaG0`, `cusaG1`, `cusaG2` and proves the Cusa–Huygens inequality on `(0, π/2)`.
- `Solution/TrigClassic/Helpers.lean` (46 lines): provides monotonicity from derivative signs, positivity propagation on intervals, and positive-denominator division lemmas.
- `Solution/TrigClassic/Main.lean` (19 lines): assembles all five classic trigonometric inequalities into `classic_trig_inequalities_aux`.
- `Solution/TrigClassic/Mitrinovic.lean` (181 lines): defines `mitF`/`mitF'`, proves the Mitrinović–Adamović inequality, and proves the auxiliary `tan x / x` bound.
- `Solution/TrigClassic/Redheffer.lean` (14 lines): combines the two half-interval cases into Redheffer's inequality on `(0, π)`.
- `Solution/TrigClassic/Taylor.lean` (130 lines): defines the Taylor remainder functions `rC1`–`rS3` and proves the seven-term derivative/sign cascade.
- `Solution/TrigClassic/Wilker.lean` (76 lines): uses the Cusa–Huygens derivative and the substitution `u = cos x ^ (1/3)` to prove the Wilker and Huygens inequalities.
- `Solution.lean` (11 lines): root-namespace wrapper matching `Challenge.lean`.

Cusa–Huygens follows from the three-step derivative cascade. Mitrinović–Adamović follows from the derivative sign of `mitF`. Wilker and Huygens follow via the substitution `u = cos x ^ (1/3)` and the Cusa–Huygens derivative. Redheffer follows from the seven-term Taylor remainder cascade, split into `(0, π/2]` and `[π/2, π)` with the symmetry `y = π - x`.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52406735845> certifies commit `5af07b1bef9fbf8924125aa3b8287516fa91f41e` on `feat/math-firehose`:

- lake build jobs: 18,272 (build log)
- comparator Solution build jobs: 18,269 (comparator log)
- lean4lean checked declarations: 27,953
- con-leche accepted declarations: 27,952
- con-ron accepted declarations: 27,952
- build log warning lines: 5
- comparator log warning lines: 5
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices for
  umbrella `Mathlib` imports (`Challenge.lean`, Solution modules, `Solution.lean`),
  the intentional `Challenge.lean` `sorry` declaration, and any linter style or
  unused-variable notices (build/comparator logs each have 5 and
  5 warning lines respectively; no proof-logic warnings or
  deprecated-lemma warnings).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-trig-inequalities-classic.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke dispatch is 52398190297 (<https://github.com/dp1x/frontier/actions/runs/52398190297>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`.

## Live absence gate (2026-12-28T22:29:22Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. tree and code_search truncated flags recorded; truncated retrieval is not proof of absence

- `mathlib4` head `7afdd1c2b034` (tree 9,598 blob paths, `truncated:false`): path hits `{"trig-inequalities-classic": 0}`; code search Cusa=2, Wilker=0, Huygens=0, Mitrinovic=0, Mitrinović=0, Redheffer=0.
- `TauCeti` head `147373006159` (tree 53,220 blob paths, `truncated:true`): path hits `{"trig-inequalities-classic": 0}`; code search Cusa=8, Wilker=2, Huygens=5, Mitrinovic=0, Mitrinović=5, Redheffer=0.
- `lean-pool` head `f0702aaad325` (tree 54,327 blob paths, `truncated:true`): path hits `{"trig-inequalities-classic": 1}`; code search Cusa=9, Wilker=0, Huygens=0, Mitrinovic=1, Mitrinović=1, Redheffer=0.
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `{"trig-inequalities-classic": 1}`; code search Cusa=11, Wilker=0, Huygens=0, Mitrinovic=0, Mitrinović=0, Redheffer=2.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `{"trig-inequalities-classic": 0}`; code search Cusa=0, Wilker=0, Huygens=0, Mitrinovic=0, Mitrinović=0, Redheffer=0.
- `open-math-agents` head `17e1c40d8495` (tree 51,441 blob paths, `truncated:true`): path hits `{"trig-inequalities-classic": 1}`; code search Cusa=14, Wilker=0, Huygens=0, Mitrinovic=0, Mitrinović=0, Redheffer=10.
- `docs/1000.yaml` matches at `v4.36.0` and `master`: (none); none is the
  target theorem.
- `mathlib4` open PR/issue queries: 10;
  all-zero flag: `true`.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
  - mathlib4: tree path hits 0; code searches Cusa=2 (unrelated Finsupp/DFinsupp NeLocus files; substring match), Wilker=0, Huygens=0, Mitrinovic=0, Mitrinović=0, Redheffer=0 (all truncated=false); docs/1000.yaml v4.36.0 and master 0 matches; 10 open PR/issue queries all total 0.
  - TauCetiProject/TauCeti: 0 path hits; code searches Cusa=8 (congruence/locus/geometry names), Wilker=2 (number-field/lambda-ring files), Huygens=5 (convex/PDE/probability files), Mitrinovic=0, Mitrinović=5 (Schur/Opial/Gruss inequality files citing Mitrinovic as literature), Redheffer=0; all truncated=false; no classic trig quintet theorem found.
  - LeanPool/lean-pool: 1 path hit LeanPool/ABCConjecture/Cost/FocusAct.lean (unrelated); code searches Cusa=9 (ABCConjecture/Lentil/Erdos1127 unrelated), Mitrinovic=1 and Mitrinović=1 (GaussianFourthMoment/MillsRatio.lean, citation/asymptotic context), Wilker/Huygens/Redheffer=0 (all truncated=false); no quintet theorem found.
  - math-proof/lemma: 1 path hit Lemma/Real/GeSin/of/Ge_0/Redheffer.lean (cubic sin lower bound x - x^3/6 ≤ sin x, citing Redheffer's rational bound) and 2 code-search Redheffer hits. DISCLOSED EXTERNAL OVERLAP: Lemma/Real/GtSin/of/In_Icc.lean contains a complete Lean proof of the strict Redheffer inequality sin x > x(π²-x²)/(π²+x²) on (0,π) (not in mathlib4 or a mathlib4 PR; no proof text copied). Other Cusa hits 11 (scheme/locus/atlas names), Wilker/Huygens/Mitrinovic 0, all truncated=false.
  - facebookresearch/atlas-lean: path 0 and all six code searches 0 (truncated=false).
  - lefttosolve2/open-math-agents: 1 path and 14 code-search Cusa hits are proposal/statement files (giansiracusa tropical linear space, harmonic energy spheres, components), not Cusa–Huygens; 10 Redheffer hits are statements/proofs about the Redheffer matrix and Mertens/Riesz/Erdos704 (non-trigonometric), not Redheffer's sin x/x inequality; Wilker/Huygens/Mitrinovic/Mitrinović 0; all truncated=false.

This certification is of the locked Challenge statement via our own Solution;
it is not a claim of novelty or priority, and external overlaps are disclosed
above. External material was used only as overlap disclosure and was not copied.
