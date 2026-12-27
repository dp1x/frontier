# Rado's inequality (1935) and Popoviciu's multiplicative AM–GM refinement (1935)

Flagship Lean project certifying the locked Challenge statement for Rado's inequality (1935) and Popoviciu's multiplicative AM–GM refinement (1935)
(`rado_and_popoviciu_amgm`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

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

## Proof architecture

All Solution modules are at most 220 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`; no deprecated `if_pos`/`if_neg`/`if_true`/`if_false`/`push_neg` or `simp` over `@[simps]`):

- `Solution/RadoPopoviciu/Helpers.lean` (111 lines): restates root `amPrefix` and `gmPrefix`; proves `log_pair_ineq` and `pow_mul_le_one_of_linear` from `Real.log_le_sub_one_of_pos`/`Real.log_lt_sub_one_of_pos`, positivity of prefix means, `gmPrefix_pow`, and the exact step identity `amPrefix_step`.
- `Solution/RadoPopoviciu/Rado.lean` (136 lines): proves `rado_step`: with `u = Gₙ/Gₙ₊₁` and `v = xₙ/Gₙ₊₁`, `uⁿ v = 1`, so `n + 1 ≤ n u + v`; multiplying by `Gₙ₊₁ > 0` and using `amPrefix_step` gives Rado's inequality and equality iff `xₙ = Gₙ`.
- `Solution/RadoPopoviciu/Popoviciu.lean` (131 lines): proves `popoviciu_step`: with `a = Aₙ/Aₙ₊₁`, `b = xₙ/Aₙ₊₁`, `n a + b = n + 1` gives `aⁿ b ≤ 1` and equality iff `a = b = 1`; clearing positive denominators yields the multiplicative AM–GM refinement and equality iff `xₙ = Aₙ`.
- `Solution/RadoPopoviciu/Main.lean` (79 lines): assembles both final chains and proves the AM–GM corollary `gmPrefix x n ≤ amPrefix x n` by induction using Rado's inequality.
- `Solution.lean` (18 lines): root-namespace wrapper matching `Challenge.lean`.

The theorem is the locked Challenge statement `rado_and_popoviciu_amgm`; helper definitions `amPrefix`, `gmPrefix` are restated verbatim in `Solution/RadoPopoviciu/Helpers.lean` because the Solution cannot import `Challenge`. The proof is classical.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52171860157> certifies commit
`b9f6bb946815de93c54ca6a6d4fd2bdf5f8cd7b4` on `feat/math-firehose`:

- lake build jobs: 18,262 (build log)
- comparator Solution build jobs: 18,259 (comparator log)
- lean4lean checked declarations: 16,392
- con-leche accepted declarations: 16,391
- con-ron accepted declarations: 16,391
- build log warning lines: 5
- comparator log warning lines: 5
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices
  for the umbrella `Mathlib` imports (`Challenge.lean`, the Solution modules,
  `Solution.lean`), the intentional `Challenge.lean` `sorry` declaration, and
  any linter style or unused-variable notice (build/comparator logs each have
  5 and 5 warning lines respectively; no
  proof-logic warnings or deprecated-lemma warnings).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-rado-popoviciu-amgm.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke test is dispatch 52169987585 (<https://github.com/dp1x/frontier/actions/runs/52169987585>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`.

## Live absence gate (2026-12-27T20:53:56Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. Absence in truncated
retrievals is not proof of absence. No complete proof of the locked statement
or open `mathlib4` PR was found in `mathlib4`; open PR/issue queries were
`6` (all zero: `true`; an unrelated open PR #41477
matched the broad "Ky Fan" phrase search in the Ky Fan target).

- `mathlib4` head `edb16c160bec` (tree 9,598 blob paths, `truncated: false`): path hits {'rado': 7}; code search `Rado`=43, `Rado Popoviciu`=0.
- `TauCeti` head `cfcbe3fbcc2f` (tree 53,036 blob paths, `truncated: true`): path hits {'rado': 14}; code search .
- `lean-pool` head `46a610aed8f0` (tree 54,320 blob paths, `truncated: true`): path hits {'rado': 2}; code search .
- `lemma` head `0ad2c2673cc5` (tree 38,549 blob paths, `truncated: true`): path hits {'rado': 5}; code search .
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'rado': 0}; code search .
- `open-math-agents` head `5d5e326dab61` (tree 54,646 blob paths, `truncated: true`): path hits {'rado': 9}; code search .

- `docs/1000.yaml` matches at `v4.36.0` and `master`: Erdős–Ko–Rado theorem, Banach–Tarski theorem, Radon–Nikodym theorem, Erdős–Rado theorem, Radon's theorem, Vinogradov's theorem; none is the
  target theorem.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
- mathlib4: 7 tree path hits are Radon's theorem and Radon-Nikodym files (substring rado in Radon); the 43 code-search hits for Rado (truncated=false) inspect as Radon/Radon-Nikodym, Rado selection lemma (Mathlib/Combinatorics/Compactness.lean), Rado's proof of von Staudt-Clausen (Mathlib/NumberTheory/Bernoulli.lean), Erdős-Ko-Rado, ordinal/Erdos-Rado references, and bibliography; "Rado Popoviciu" code search = 0. docs/1000.yaml at v4.36.0 and master matches only Erdős–Ko–Rado, Banach–Tarski, Radon–Nikodym, Erdős–Rado, Radon's theorem, Vinogradov; no 1935 Rado AM-GM refinement or Popoviciu multiplicative inequality.
- TauCetiProject/TauCeti: 14 tree path hits are Rado/Radon/Erdős-Ko-Rado combinatorics (DecoratedGraph/Rado.lean, WeaklyRado.lean, Matroid/Rado.lean, Ramsey/Rado/*, Kneser/ErdosKoRado.lean) and Radon-Nikodym analysis files; none is the 1935 scalar AM-GM refinement.
- LeanPool/lean-pool: 2 tree path hits (Collatz/RozierTerracolParadox.lean and MeasureTheory/RadonNikodymL2.lean) are unrelated; code search Rado 785 hits truncated at 100 returned items (items_truncated=true), not used to claim absence; targeted path/profile checks found no Rado-Popoviciu prefix mean refinement.
- math-proof/lemma: 5 tree path hits are Bombieri-Vinogradov, Radon measure, Erdős-Ko-Rado, matroid Rado (Lemma/Finset/Matroid/Rado.lean), Radon-Nikodym; 96 Rado code-search hits (truncated=false) are the same unrelated Rado selection/matroid/Radon/Bombieri-Vinogradov usage; no 1935 scalar AM-GM result.
- facebookresearch/atlas-lean: tree path hits 0, code search Rado 0 (truncated=false).
- lefttosolve2/open-math-agents: 9 tree path hits are Bombieri-Vinogradov proofs, Erdős-Rado sunflower (Erdos535) and Erdős-Rado partition calculus (Erdos70); code search Rado 1008 hits truncated at 100 returned items (items_truncated=true); sampled files are those same unrelated number-theory/combinatorics results. No 1935 Rado AM-GM or Popoviciu multiplicative inequality found.

This certification is of the locked Challenge statements via our own Solution;
it is not a claim of novelty or priority, and the external overlaps above
substantially predate this work.

## References

- The project brief attributes the theorem to the named author/year in the
  Challenge docstring; bibliographic details were not independently verified in
  this workspace.
