# Schur's inequality for all real exponents r with all equality characterizations (Lean 4 kernel-verified)

Flagship Lean project certifying the locked Challenge statement for Schur's inequality for all real exponents r
(`schur_general_real`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

```lean
import Mathlib

/-- **Schur's inequality for all real exponents `r : ℝ`** with all three exact equality
    characterizations (`r = 0`, `r > 0`, and `r < 0` on positive triples). -/
theorem schur_general_real :
    (∀ (r : ℝ), 0 ≤ r → ∀ (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z →
      0 ≤ x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) +
        z ^ r * (z - x) * (z - y)) ∧
    (∀ (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z →
      (x ^ (0 : ℝ) * (x - y) * (x - z) + y ^ (0 : ℝ) * (y - z) * (y - x) +
        z ^ (0 : ℝ) * (z - x) * (z - y) = 0 ↔ x = y ∧ y = z)) ∧
    (∀ (r : ℝ), 0 < r → ∀ (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z →
      (x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) +
        z ^ r * (z - x) * (z - y) = 0 ↔
        (x = y ∧ y = z) ∨ (x = y ∧ z = 0) ∨ (y = z ∧ x = 0) ∨ (z = x ∧ y = 0))) ∧
    (∀ (r : ℝ), r < 0 → ∀ (x y z : ℝ), 0 < x → 0 < y → 0 < z →
      0 ≤ x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) +
        z ^ r * (z - x) * (z - y) ∧
      (x ^ r * (x - y) * (x - z) + y ^ r * (y - z) * (y - x) +
        z ^ r * (z - x) * (z - y) = 0 ↔ x = y ∧ y = z)) := by
  sorry
```

## Proof architecture

All Solution modules are at most 260 lines (below the 300-line hard cap; the
upgraded `preflight_flagship.py --strict-lean` static RSI scan reports 0
deprecated identifiers, 0 Phase 43–44 traps, and 0 modules over 260 lines).
There are zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
`implemented_by`, `extern`, or `decide := true` tokens in Solution. The theorem
is the locked Challenge statement `schur_general_real`; the proof is classical
and exports exactly `propext`, `Classical.choice`, and `Quot.sound`.

- `Solution/Schur/Main.lean` (260 lines): defines the symmetric Schur expression, reorders triples by transpositions, proves the real-rpow Schur inequalities, the r=0 sum-of-squares equality, and all equality cases for r>0 and r<0.
- `Solution.lean` (20 lines): root-namespace wrapper matching `Challenge.lean`.

Define the symmetric Schur sum `expr r x y z`; prove invariance under transpositions and reorder to z≤y≤x by finite case analysis. For r≥0 factor as (x-y)(x^r(x-z)-y^r(y-z))+z^r(x-z)(y-z) and apply rpow monotonicity; for r=0 use the sum-of-squares identity and nonnegativity; for r>0 split on the sum-zero nonnegative terms, analyze z=0 via x^r x - y^r y and the zero-product boundary cases; for r<0 on positive triples use antitone rpow and the second factorization. Equality proofs use explicit sq_eq_zero_iff and rpow positivity/injectivity.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52541402888> certifies commit `8bbba42e87611a129985418e613d3f50f8349721` on `feat/math-firehose`:

- lake build jobs: 18,256 (build log)
- comparator Solution build jobs: 18,253 (comparator log)
- lean4lean checked declarations: 16,259
- con-leche accepted declarations: 16,258
- con-ron accepted declarations: 16,258
- build log warning lines: 5
- comparator log warning lines: 5
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices
  for the umbrella `Mathlib` imports (`Challenge.lean`, the Solution modules,
  `Solution.lean`), the intentional `Challenge.lean` `sorry` declaration, and
  linter style/unused-variable notices (build/comparator warning lines:
  5 and 5 respectively; no proof-logic warnings or
  deprecated-lemma warnings).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-schur-general-real.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke dispatch is 52539335706 (<https://github.com/dp1x/frontier/actions/runs/52539335706>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`.

## Live absence gate (2026-12-29T14:24:48Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. tree and code_search truncated flags recorded; truncated retrieval is not proof of absence

- `mathlib4` head `46fba80fd27f` (tree 9,600 blob paths, `truncated:false`): path hits `3`; code search Schur=21, Schur inequality=4, Schur rpow=2.
- `TauCeti` head `6eb5ff9da9da` (tree 53,256 blob paths, `truncated:true`): path hits `51`; code search Schur=1332 (truncated at 100), Schur inequality=88, Schur rpow=115 (truncated at 100).
- `lean-pool` head `76d9169b5cbe` (tree 54,289 blob paths, `truncated:true`): path hits `34`; code search Schur=1190 (truncated at 100), Schur inequality=108 (truncated at 100), Schur rpow=229 (truncated at 100).
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `41`; code search Schur=497 (truncated at 100), Schur inequality=8, Schur rpow=4.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `0`; code search Schur=0, Schur inequality=0, Schur rpow=0.
- `open-math-agents` head `e5bd381560a1` (tree 51,022 blob paths, `truncated:true`): path hits `4`; code search Schur=754 (truncated at 100), Schur inequality=115 (truncated at 100), Schur rpow=108 (truncated at 100).
- `docs/1000.yaml` matches at `v4.36.0` and `master`: ["Schur's theorem", "Schur's lemma", "Schur–Zassenhaus theorem", "Jordan–Schur theorem"]; none is the
  target theorem.
- `mathlib4` open PR/issue queries: 4;
  all-zero flag: `false`.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
  - mathlib4: tree 9,600 blob paths (truncated=false), 3 path hits (`CategoryTheory/Preadditive/Schur.lean`, `GroupTheory/SchurZassenhaus.lean`, `LinearAlgebra/Matrix/SchurComplement.lean`); code search Schur=21 (truncated=false; Schur lemma/complement/Zassenhaus/representation theory), Schur inequality=4 (PosDef.lean Schur complement + docs/references/undergrad/1000; truncated=false), Schur rpow=2 (Schreier + docs/undergrad; truncated=false); docs/1000.yaml at v4.36.0 and master matches Schur's theorem, Schur's lemma, Schur–Zassenhaus theorem, Jordan–Schur theorem (none is Schur's inequality); 4 open PR/issue queries: 3 zero, `Schur rpow` pr_open=1 PR #28787 (a domain whose ring of differences is not a domain, unrelated), issue=0.
  - TauCeti: tree 53,256 blob paths (truncated=true), 51 path hits; code search Schur=1332 (truncated at 100), Schur inequality=88 (truncated=false), Schur rpow=115 (truncated at 100); DISCLOSED EXTERNAL OVERLAP: TauCeti/Analysis/SpecialFunctions/Pow/SchurInequality.lean proves real-rpow Schur inequality and equality iff x=y=z for positive x,y,z and every real t, and TauCeti/Algebra/Order/Ring/SchurInequality.lean proves natural-power forms and the four-case equality for nonzero natural n, with TauCeti/Analysis/Convex/SchurInequality.lean generalizing to quasiconvex weights; these are external (not mathlib4, not a mathlib4 PR), overlap the positive-triple/natural-power cases, and no proof text was copied. Other Schur hits are Schur complement/Horn/test/product/lemma material, unrelated.
  - lean-pool: tree 54,289 blob paths (truncated=true), 34 path hits; code search Schur=1190 (truncated at 100), Schur inequality=108 (truncated at 100), Schur rpow=229 (truncated at 100); sampled hits are Schur test/complement/Horn/spectral-regularization material; no matching real-rpow Schur inequality found in sampled items; truncated retrieval is not proof of absence.
  - math-proof/lemma: tree 38,591 blob paths (truncated=true), 41 path hits; code search Schur=497 (truncated at 100), Schur inequality=8 (truncated=false; Young/MvPolynomial/category theory), Schur rpow=4 (truncated=false; kernel/operator/zeta material); no Schur inequality overlap found.
  - atlas-lean: tree 67,277 blob paths (truncated=true), 0 path hits; all 3 code searches total 0 (truncated=false).
  - open-math-agents: tree 51,022 blob paths (truncated=true), 4 path hits; code search Schur=754 (truncated at 100), Schur inequality=115 (truncated at 100), Schur rpow=108 (truncated at 100); sampled hits are Schur–van der Waerden/Sylvester–Schur and unrelated reductions; no proof of the real-rpow Schur inequality found.

This certification is of the locked Challenge statement via our own Solution;
it is not a claim of novelty or priority, and external overlaps are disclosed
above. External material was used only as overlap disclosure and was not copied.
