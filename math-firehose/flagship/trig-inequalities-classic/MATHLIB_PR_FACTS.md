# Mathlib upstream facts - Classic trigonometric inequality quintet

**Facts only. This is not PR text.** A human must write any Mathlib PR, review,
or Zulip prose and make any attribution or placement decision.

Collected 2026-12-28 via GitHub API (live absence gate recorded
2026-12-28T22:29:22Z).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches (none); no
  target theorem entry.
- `mathlib4` open PRs and issues (`search/issues`): 10
  queries for this target, all-zero flag
  `true`.
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. The live gate's six-repository tree/code results and
  truncation flags are recorded below and in `VERIFICATION.json`.

## Live absence gate (2026-12-28T22:29:22Z)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and open-math-agents
are `truncated: true` in the recursive API; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `7afdd1c2b034` (tree 9,598 blob paths, `truncated:false`): path hits `{"trig-inequalities-classic": 0}`; code search Cusa=2, Wilker=0, Huygens=0, Mitrinovic=0, Mitrinović=0, Redheffer=0.
- `TauCeti` head `147373006159` (tree 53,220 blob paths, `truncated:true`): path hits `{"trig-inequalities-classic": 0}`; code search Cusa=8, Wilker=2, Huygens=5, Mitrinovic=0, Mitrinović=5, Redheffer=0.
- `lean-pool` head `f0702aaad325` (tree 54,327 blob paths, `truncated:true`): path hits `{"trig-inequalities-classic": 1}`; code search Cusa=9, Wilker=0, Huygens=0, Mitrinovic=1, Mitrinović=1, Redheffer=0.
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `{"trig-inequalities-classic": 1}`; code search Cusa=11, Wilker=0, Huygens=0, Mitrinovic=0, Mitrinović=0, Redheffer=2.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `{"trig-inequalities-classic": 0}`; code search Cusa=0, Wilker=0, Huygens=0, Mitrinovic=0, Mitrinović=0, Redheffer=0.
- `open-math-agents` head `17e1c40d8495` (tree 51,441 blob paths, `truncated:true`): path hits `{"trig-inequalities-classic": 1}`; code search Cusa=14, Wilker=0, Huygens=0, Mitrinovic=0, Mitrinović=0, Redheffer=10.

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- mathlib4: tree path hits 0; code searches Cusa=2 (unrelated Finsupp/DFinsupp NeLocus files; substring match), Wilker=0, Huygens=0, Mitrinovic=0, Mitrinović=0, Redheffer=0 (all truncated=false); docs/1000.yaml v4.36.0 and master 0 matches; 10 open PR/issue queries all total 0.
- TauCetiProject/TauCeti: 0 path hits; code searches Cusa=8 (congruence/locus/geometry names), Wilker=2 (number-field/lambda-ring files), Huygens=5 (convex/PDE/probability files), Mitrinovic=0, Mitrinović=5 (Schur/Opial/Gruss inequality files citing Mitrinovic as literature), Redheffer=0; all truncated=false; no classic trig quintet theorem found.
- LeanPool/lean-pool: 1 path hit LeanPool/ABCConjecture/Cost/FocusAct.lean (unrelated); code searches Cusa=9 (ABCConjecture/Lentil/Erdos1127 unrelated), Mitrinovic=1 and Mitrinović=1 (GaussianFourthMoment/MillsRatio.lean, citation/asymptotic context), Wilker/Huygens/Redheffer=0 (all truncated=false); no quintet theorem found.
- math-proof/lemma: 1 path hit Lemma/Real/GeSin/of/Ge_0/Redheffer.lean (cubic sin lower bound x - x^3/6 ≤ sin x, citing Redheffer's rational bound) and 2 code-search Redheffer hits. DISCLOSED EXTERNAL OVERLAP: Lemma/Real/GtSin/of/In_Icc.lean contains a complete Lean proof of the strict Redheffer inequality sin x > x(π²-x²)/(π²+x²) on (0,π) (not in mathlib4 or a mathlib4 PR; no proof text copied). Other Cusa hits 11 (scheme/locus/atlas names), Wilker/Huygens/Mitrinovic 0, all truncated=false.
- facebookresearch/atlas-lean: path 0 and all six code searches 0 (truncated=false).
- lefttosolve2/open-math-agents: 1 path and 14 code-search Cusa hits are proposal/statement files (giansiracusa tropical linear space, harmonic energy spheres, components), not Cusa–Huygens; 10 Redheffer hits are statements/proofs about the Redheffer matrix and Mertens/Riesz/Erdos704 (non-trigonometric), not Redheffer's sin x/x inequality; Wilker/Huygens/Mitrinovic/Mitrinović 0; all truncated=false.

## Formal declaration

Locked statement in `Challenge.lean`:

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

The theorem is the locked Challenge statement `classic_trig_inequalities`; helper
definitions are restated verbatim in `Solution/TrigClassic/Helpers.lean`
because the Solution cannot import `Challenge`. The proof is classical.

## Proof method (summary)

Cusa–Huygens follows from the three-step derivative cascade. Mitrinović–Adamović follows from the derivative sign of `mitF`. Wilker and Huygens follow via the substitution `u = cos x ^ (1/3)` and the Cusa–Huygens derivative. Redheffer follows from the seven-term Taylor remainder cascade, split into `(0, π/2]` and `[π/2, π)` with the symmetry `y = π - x`.

Solution modules:

- `Solution/TrigClassic/Case1.lean` (74 lines)
- `Solution/TrigClassic/Case2.lean` (169 lines)
- `Solution/TrigClassic/Cusa.lean` (117 lines)
- `Solution/TrigClassic/Helpers.lean` (46 lines)
- `Solution/TrigClassic/Main.lean` (19 lines)
- `Solution/TrigClassic/Mitrinovic.lean` (181 lines)
- `Solution/TrigClassic/Redheffer.lean` (14 lines)
- `Solution/TrigClassic/Taylor.lean` (130 lines)
- `Solution/TrigClassic/Wilker.lean` (76 lines)
- `Solution.lean` (11 lines)

## CI facts

- Certified at commit `5af07b1bef9fbf8924125aa3b8287516fa91f41e` by run <https://github.com/dp1x/frontier/actions/runs/52406735845>.
- Reject-sorry smoke run: dispatch 52398190297 (<https://github.com/dp1x/frontier/actions/runs/52398190297>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,272 (build log)
- comparator Solution build jobs: 18,269 (comparator log)
- lean4lean checked declarations: 27,953
- con-leche accepted declarations: 27,952
- con-ron accepted declarations: 27,952
- build log warning lines: 5
- comparator log warning lines: 5
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, Solution modules, `Solution.lean`), the intentional
  `Challenge.lean` `sorry`, and any linter style or unused-variable notice; no
  proof-logic warnings or deprecated-lemma warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external overlaps are disclosed above.
