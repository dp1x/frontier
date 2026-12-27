# Mathlib upstream facts — Rado's inequality (1935) and Popoviciu's multiplicative AM–GM refinement (1935)

**Facts only. This is not PR text.** A human must write any Mathlib PR, review, or
Zulip prose and make any attribution or placement decision.

Collected 2026-12-27 via `gh api` / `curl` (no web search tool).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches Erdős–Ko–Rado theorem, Banach–Tarski theorem, Radon–Nikodym theorem, Erdős–Rado theorem, Radon's theorem, Vinogradov's theorem;
  no target theorem entry.
- `mathlib4` open PRs and issues (`search/issues`): 6 queries for this
  target, all-zero flag `true` (except the disclosed unrelated
  open PR #41477 matching the broad "Ky Fan" phrase; it is a Hilbert-Schmidt
  inner product/norm PR, not the scalar inequality).
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. The live gate's six-repository tree/code results and
  truncation flags are recorded below and in `VERIFICATION.json`.

## Live absence gate (2026-12-27T20:53:56Z)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and open-math-agents
are `truncated: true` in the recursive API; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `edb16c160bec` (tree 9,598 blob paths, `truncated: false`): path hits {'rado': 7}; code search `Rado`=43, `Rado Popoviciu`=0.
- `TauCeti` head `cfcbe3fbcc2f` (tree 53,036 blob paths, `truncated: true`): path hits {'rado': 14}; code search .
- `lean-pool` head `46a610aed8f0` (tree 54,320 blob paths, `truncated: true`): path hits {'rado': 2}; code search .
- `lemma` head `0ad2c2673cc5` (tree 38,549 blob paths, `truncated: true`): path hits {'rado': 5}; code search .
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'rado': 0}; code search .
- `open-math-agents` head `5d5e326dab61` (tree 54,646 blob paths, `truncated: true`): path hits {'rado': 9}; code search .

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- mathlib4: 7 tree path hits are Radon's theorem and Radon-Nikodym files (substring rado in Radon); the 43 code-search hits for Rado (truncated=false) inspect as Radon/Radon-Nikodym, Rado selection lemma (Mathlib/Combinatorics/Compactness.lean), Rado's proof of von Staudt-Clausen (Mathlib/NumberTheory/Bernoulli.lean), Erdős-Ko-Rado, ordinal/Erdos-Rado references, and bibliography; "Rado Popoviciu" code search = 0. docs/1000.yaml at v4.36.0 and master matches only Erdős–Ko–Rado, Banach–Tarski, Radon–Nikodym, Erdős–Rado, Radon's theorem, Vinogradov; no 1935 Rado AM-GM refinement or Popoviciu multiplicative inequality.
- TauCetiProject/TauCeti: 14 tree path hits are Rado/Radon/Erdős-Ko-Rado combinatorics (DecoratedGraph/Rado.lean, WeaklyRado.lean, Matroid/Rado.lean, Ramsey/Rado/*, Kneser/ErdosKoRado.lean) and Radon-Nikodym analysis files; none is the 1935 scalar AM-GM refinement.
- LeanPool/lean-pool: 2 tree path hits (Collatz/RozierTerracolParadox.lean and MeasureTheory/RadonNikodymL2.lean) are unrelated; code search Rado 785 hits truncated at 100 returned items (items_truncated=true), not used to claim absence; targeted path/profile checks found no Rado-Popoviciu prefix mean refinement.
- math-proof/lemma: 5 tree path hits are Bombieri-Vinogradov, Radon measure, Erdős-Ko-Rado, matroid Rado (Lemma/Finset/Matroid/Rado.lean), Radon-Nikodym; 96 Rado code-search hits (truncated=false) are the same unrelated Rado selection/matroid/Radon/Bombieri-Vinogradov usage; no 1935 scalar AM-GM result.
- facebookresearch/atlas-lean: tree path hits 0, code search Rado 0 (truncated=false).
- lefttosolve2/open-math-agents: 9 tree path hits are Bombieri-Vinogradov proofs, Erdős-Rado sunflower (Erdos535) and Erdős-Rado partition calculus (Erdos70); code search Rado 1008 hits truncated at 100 returned items (items_truncated=true); sampled files are those same unrelated number-theory/combinatorics results. No 1935 Rado AM-GM or Popoviciu multiplicative inequality found.

## Formal declaration

Locked statement in `Challenge.lean`:

```lean
import Mathlib

/-- Prefix arithmetic mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def amPrefix (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, x i) / (k : ℝ)

/-- Prefix geometric mean of the first `k` entries of `x : ℕ → ℝ`. -/
noncomputable def gmPrefix (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, x i) ^ ((k : ℝ)⁻¹)

/-- **Rado's inequality (1935)** and **Popoviciu's multiplicative inequality (1935)**
    refining AM–GM, with exact equality characterizations and monotonicity corollaries. -/
theorem rado_and_popoviciu_amgm (x : ℕ → ℝ) (hx : ∀ i : ℕ, 0 < x i) :
    (∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * (amPrefix x n - gmPrefix x n) ≤
        ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - gmPrefix x (n + 1)) ∧
      ((n : ℝ) * (amPrefix x n - gmPrefix x n) =
        ((n + 1 : ℕ) : ℝ) * (amPrefix x (n + 1) - gmPrefix x (n + 1)) ↔
          x n = gmPrefix x n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (amPrefix x n / gmPrefix x n) ^ n ≤
        (amPrefix x (n + 1) / gmPrefix x (n + 1)) ^ (n + 1) ∧
      ((amPrefix x n / gmPrefix x n) ^ n =
        (amPrefix x (n + 1) / gmPrefix x (n + 1)) ^ (n + 1) ↔
          x n = amPrefix x n)) ∧
    (∀ n : ℕ, 1 ≤ n → gmPrefix x n ≤ amPrefix x n) := by
  sorry
```

The theorem is the locked Challenge statement `rado_and_popoviciu_amgm`; helper definitions `amPrefix`, `gmPrefix` are restated verbatim in `Solution/RadoPopoviciu/Helpers.lean` because the Solution cannot import `Challenge`. The proof is classical.

## Proof method (summary)

restates root `amPrefix` and `gmPrefix`; proves `log_pair_ineq` and `pow_mul_le_one_of_linear` from `Real.log_le_sub_one_of_pos`/`Real.log_lt_sub_one_of_pos`, positivity of prefix means, `gmPrefix_pow`, and the exact step identity `amPrefix_step`; assembles both final chains and proves the AM–GM corollary `gmPrefix x n ≤ amPrefix x n` by induction using Rado's inequality.

## CI facts

- Certified at commit `b9f6bb946815de93c54ca6a6d4fd2bdf5f8cd7b4` by run <https://github.com/dp1x/frontier/actions/runs/52171860157>.
- Reject-sorry smoke run: dispatch 52169987585 (<https://github.com/dp1x/frontier/actions/runs/52169987585>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,262 (build log)
- comparator Solution build jobs: 18,259 (comparator log)
- lean4lean checked declarations: 16,392
- con-leche accepted declarations: 16,391
- con-ron accepted declarations: 16,391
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
