# Mathlib upstream facts - Schur's inequality for all real exponents r

**Facts only. This is not PR text.** A human must write any Mathlib PR, review,
or Zulip prose and make any attribution or placement decision.

Collected 2026-12-29 via GitHub API (live absence gate recorded
2026-12-29T14:24:48Z).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches
  `["Schur's theorem", "Schur's lemma", "Schur–Zassenhaus theorem", "Jordan–Schur theorem"]`; none is the target theorem.
- `mathlib4` open PRs and issues (`search/issues`): 4
  queries for this target, all-zero flag
  `false`.
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. The live gate's six-repository tree/code results and
  truncation flags are recorded below and in `VERIFICATION.json`.

## Live absence gate (2026-12-29T14:24:48Z)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and open-math-agents
are `truncated: true` in the recursive API; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `46fba80fd27f` (tree 9,600 blob paths, `truncated:false`): path hits `3`; code search Schur=21, Schur inequality=4, Schur rpow=2.
- `TauCeti` head `6eb5ff9da9da` (tree 53,256 blob paths, `truncated:true`): path hits `51`; code search Schur=1332 (truncated at 100), Schur inequality=88, Schur rpow=115 (truncated at 100).
- `lean-pool` head `76d9169b5cbe` (tree 54,289 blob paths, `truncated:true`): path hits `34`; code search Schur=1190 (truncated at 100), Schur inequality=108 (truncated at 100), Schur rpow=229 (truncated at 100).
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `41`; code search Schur=497 (truncated at 100), Schur inequality=8, Schur rpow=4.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `0`; code search Schur=0, Schur inequality=0, Schur rpow=0.
- `open-math-agents` head `e5bd381560a1` (tree 51,022 blob paths, `truncated:true`): path hits `4`; code search Schur=754 (truncated at 100), Schur inequality=115 (truncated at 100), Schur rpow=108 (truncated at 100).

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- mathlib4: tree 9,600 blob paths (truncated=false), 3 path hits (`CategoryTheory/Preadditive/Schur.lean`, `GroupTheory/SchurZassenhaus.lean`, `LinearAlgebra/Matrix/SchurComplement.lean`); code search Schur=21 (truncated=false; Schur lemma/complement/Zassenhaus/representation theory), Schur inequality=4 (PosDef.lean Schur complement + docs/references/undergrad/1000; truncated=false), Schur rpow=2 (Schreier + docs/undergrad; truncated=false); docs/1000.yaml at v4.36.0 and master matches Schur's theorem, Schur's lemma, Schur–Zassenhaus theorem, Jordan–Schur theorem (none is Schur's inequality); 4 open PR/issue queries: 3 zero, `Schur rpow` pr_open=1 PR #28787 (a domain whose ring of differences is not a domain, unrelated), issue=0.
- TauCeti: tree 53,256 blob paths (truncated=true), 51 path hits; code search Schur=1332 (truncated at 100), Schur inequality=88 (truncated=false), Schur rpow=115 (truncated at 100); DISCLOSED EXTERNAL OVERLAP: TauCeti/Analysis/SpecialFunctions/Pow/SchurInequality.lean proves real-rpow Schur inequality and equality iff x=y=z for positive x,y,z and every real t, and TauCeti/Algebra/Order/Ring/SchurInequality.lean proves natural-power forms and the four-case equality for nonzero natural n, with TauCeti/Analysis/Convex/SchurInequality.lean generalizing to quasiconvex weights; these are external (not mathlib4, not a mathlib4 PR), overlap the positive-triple/natural-power cases, and no proof text was copied. Other Schur hits are Schur complement/Horn/test/product/lemma material, unrelated.
- lean-pool: tree 54,289 blob paths (truncated=true), 34 path hits; code search Schur=1190 (truncated at 100), Schur inequality=108 (truncated at 100), Schur rpow=229 (truncated at 100); sampled hits are Schur test/complement/Horn/spectral-regularization material; no matching real-rpow Schur inequality found in sampled items; truncated retrieval is not proof of absence.
- math-proof/lemma: tree 38,591 blob paths (truncated=true), 41 path hits; code search Schur=497 (truncated at 100), Schur inequality=8 (truncated=false; Young/MvPolynomial/category theory), Schur rpow=4 (truncated=false; kernel/operator/zeta material); no Schur inequality overlap found.
- atlas-lean: tree 67,277 blob paths (truncated=true), 0 path hits; all 3 code searches total 0 (truncated=false).
- open-math-agents: tree 51,022 blob paths (truncated=true), 4 path hits; code search Schur=754 (truncated at 100), Schur inequality=115 (truncated at 100), Schur rpow=108 (truncated at 100); sampled hits are Schur–van der Waerden/Sylvester–Schur and unrelated reductions; no proof of the real-rpow Schur inequality found.

## Formal declaration

Locked statement in `Challenge.lean`:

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

The theorem is the locked Challenge statement `schur_general_real`. The proof is
classical and exports exactly `propext`, `Classical.choice`, and `Quot.sound`.

## Proof method (summary)

Define the symmetric Schur sum `expr r x y z`; prove invariance under transpositions and reorder to z≤y≤x by finite case analysis. For r≥0 factor as (x-y)(x^r(x-z)-y^r(y-z))+z^r(x-z)(y-z) and apply rpow monotonicity; for r=0 use the sum-of-squares identity and nonnegativity; for r>0 split on the sum-zero nonnegative terms, analyze z=0 via x^r x - y^r y and the zero-product boundary cases; for r<0 on positive triples use antitone rpow and the second factorization. Equality proofs use explicit sq_eq_zero_iff and rpow positivity/injectivity.

Solution modules:

- `Solution/Schur/Main.lean` (260 lines)
- `Solution.lean` (20 lines)

## CI facts

- Certified at commit `8bbba42e87611a129985418e613d3f50f8349721` by run <https://github.com/dp1x/frontier/actions/runs/52541402888>.
- Reject-sorry smoke run: dispatch 52539335706 (<https://github.com/dp1x/frontier/actions/runs/52539335706>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,256 (build log)
- comparator Solution build jobs: 18,253 (comparator log)
- lean4lean checked declarations: 16,259
- con-leche accepted declarations: 16,258
- con-ron accepted declarations: 16,258
- build log warning lines: 5
- comparator log warning lines: 5
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, Solution modules, `Solution.lean`), the intentional
  `Challenge.lean` `sorry`, and linter style/unused-variable notices; no
  proof-logic warnings or deprecated-lemma warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external overlaps are disclosed above.
