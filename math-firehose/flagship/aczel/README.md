# Aczél's inequality (1956) with exact equality case

Flagship Lean project certifying the locked Challenge statement for Aczél's inequality (1956) with exact equality case
(`aczel_full`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

```lean
import Mathlib

/-- **Aczél's inequality (1956)** with exact equality characterization in the strict
    interior (`∑ aᵢ² < a₀²`, `∑ bᵢ² < b₀²`). Works for all `n : ℕ` and all signs of `a₀, b₀`. -/
theorem aczel_full {n : ℕ} (a₀ b₀ : ℝ) (a b : Fin n → ℝ)
    (ha : ∑ i : Fin n, a i ^ 2 ≤ a₀ ^ 2)
    (hb : ∑ i : Fin n, b i ^ 2 ≤ b₀ ^ 2) :
    (a₀ ^ 2 - ∑ i : Fin n, a i ^ 2) * (b₀ ^ 2 - ∑ i : Fin n, b i ^ 2) ≤
      (a₀ * b₀ - ∑ i : Fin n, a i * b i) ^ 2 ∧
    (∑ i : Fin n, a i ^ 2 < a₀ ^ 2 → ∑ i : Fin n, b i ^ 2 < b₀ ^ 2 →
      ((a₀ ^ 2 - ∑ i : Fin n, a i ^ 2) * (b₀ ^ 2 - ∑ i : Fin n, b i ^ 2) =
        (a₀ * b₀ - ∑ i : Fin n, a i * b i) ^ 2 ↔
        ∃ c : ℝ, (a₀ = c * b₀ ∧ ∀ i, a i = c * b i) ∨
                 (b₀ = c * a₀ ∧ ∀ i, b i = c * a i))) := by
  sorry
```

## Proof architecture

All Solution modules are below 300 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`):

- `Solution/Aczel/Core.lean` (143 lines): proves `aczel_core` for nonnegative `a₀, b₀`: Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`), the algebraic gap identity `(a₀ b₀ - √A√B)^2 - (a₀^2-A)(b₀^2-B) = (a₀√B - b₀√A)^2`, monotonicity of the two gaps, and the equality case in the strict interior by forcing `C = √A√B`, `a₀√B = b₀√A` and then `∑ (a_i - c b_i)^2 = 0` with `c = a₀/b₀`.
- `Solution/Aczel/Main.lean` (174 lines): reduces `aczel_full_aux` to `aczel_core` by replacing `a₀,b₀` with `|a₀|,|b₀|` and `a,b` with sign-adjusted `a',b'`; verifies squares and the squared cross-difference are unchanged; transfers the equality characterization and converts the core proportionality `a₀ = c b₀, a = c b` to the Challenge's symmetric disjunction (using `c⁻¹` for the second branch).
- `Solution.lean` (14 lines): root-namespace wrapper matching `Challenge.lean`.

The theorem is the locked Challenge statement `aczel_full`; it works for all n : ℕ including n = 0 and all signs of a₀,b₀. No helper definitions are needed beyond Mathlib.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52157834641> certifies commit
`9c8521006e02a36c70e9d249d04169faeaf5943a` on `feat/math-firehose`:

- lake build jobs: 18,258 (build log)
- comparator Solution build jobs: 18,255 (comparator log)
- lean4lean checked declarations: 12,676
- con-leche accepted declarations: 12,675
- con-ron accepted declarations: 12,675
- build log warning lines: 7
- comparator log warning lines: 7
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices
  for the umbrella `Mathlib` imports (`Challenge.lean`, the Solution modules,
  `Solution.lean`), the intentional `Challenge.lean` `sorry` declaration, and
  any linter unused-variable notice (build/comparator logs each have
  7 and 7 warning lines respectively; no
  proof-logic warnings or deprecated-lemma warnings).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-aczel.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke test is dispatch 52155575846 (<https://github.com/dp1x/frontier/actions/runs/52155575846>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`.

## Live absence gate (2026-12-27T18:51:33Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. Absence in truncated
retrievals is not proof of absence. No complete proof of the locked statement
or open `mathlib4` PR was found in `mathlib4`; open PR/issue queries were
`4` (all zero: `true`).

- `mathlib4` head `6da0f12ac0af` (tree 9,597 blob paths, `truncated: false`): path hits {'aczel': 0}; code search `Aczel`=0, `Aczel`=0, `Aczél`=0.
- `TauCeti` head `47b8dff129a7` (tree 53,037 blob paths, `truncated: true`): path hits {'aczel': 0}; code search `Aczel`=0.
- `lean-pool` head `ac8ee5c36e28` (tree 54,316 blob paths, `truncated: true`): path hits {'aczel': 0}; code search `Aczel`=0.
- `lemma` head `0ad2c2673cc5` (tree 38,549 blob paths, `truncated: true`): path hits {'aczel': 0}; code search `Aczel`=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'aczel': 0}; code search `Aczel`=0.
- `open-math-agents` head `97cc9afcbfb7` (tree 54,967 blob paths, `truncated: true`): path hits {'aczel': 0}; code search `Aczel`=4.

- `docs/1000.yaml` matches at `v4.36.0` and `master`: (none); none is the
  target theorem.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
- lefttosolve2/open-math-agents statements/mo-485048.lean (53 lines, contains sorry; Richter-Aczel normal form), statements/mo-419900.lean (325 lines, contains sorry; Richter-Aczel reflection), proofs/mo-419900.lean (3508 lines, 0 banned; Richter-Aczel equivalence), statements/mo-265193.lean (149 lines, contains sorry; Aczel anti-foundation final coalgebra). All are set-theory/coalgebra results unrelated to Aczel's 1956 inequality.
- Out-of-gate context, not in the six gate repositories: jzilly/QuantumRelational (Lean 4 accompanying arXiv:2603.11900; tree 48 paths truncated=false; code search Aczel total 5 files) mentions Aczel's strict-t-norm representation theorem for the functional equation of continuous associative t-norms (QuantumRelational/Composite.lean 1308 lines; former axiom aczel_continuous_associative_is_mul, deleted; README.md, PAPER_MAPPING.md, scripts/DEPENDENCY_REPORT.md, QuantumRelational/AxiomCheck.lean). This is Aczel's functional-equation/t-norm theorem, not the 1956 reverse Cauchy-Schwarz inequality.

This certification is of the locked Challenge statements via our own Solution;
it is not a claim of novelty or priority, and the external overlaps above
substantially predate this work.

## References

- The project brief attributes the theorem to the named author/year in the
  Challenge docstring; bibliographic details were not independently verified in
  this workspace.
