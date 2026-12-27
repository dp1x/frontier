# Mathlib upstream facts — Aczél's inequality (1956) with exact equality case

**Facts only. This is not PR text.** A human must write any Mathlib PR, review, or
Zulip prose and make any attribution or placement decision.

Collected 2026-12-27 via `gh api` / `curl` (no web search tool).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches (none);
  no target theorem entry.
- `mathlib4` recursive tree API at `master` (`6da0f12ac0af`, 9,597 blob paths,
  `truncated: false`): no Bonse / Farhadian / Popoviciu / Aczel path hit; the
  only Popoviciu code-search hit is `Mathlib/Probability/Moments/Variance.lean`
  (variance Popoviciu, not convex Popoviciu).
- `mathlib4` code search (`search/code`): Bonse 0, Farhadian 0, Popoviciu 1
  (variance), Aczel 0, Aczél 0; no result list truncated.
- `mathlib4` open PRs and issues (`search/issues`): Bonse/Farhadian/Popoviciu/
  Aczel/Aczél queries all total counts 0 (4 queries for this target).
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. Related Mathlib infrastructure exists: `Nat.nth`,
  `Nat.bertrand`, `Nat.nth_add_one_le_iff`, `ConvexOn`, `Tuple.sortDesc`,
  `finProdFinEquiv`, and `Finset.sum_mul_sq_le_sq_mul_sq`.

## Live 4-check absence gate (2026-12-27)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and
open-math-agents are `truncated: true`; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `6da0f12ac0af` (tree 9,597 blob paths, `truncated: false`): path hits {'aczel': 0}; code search `Aczel`=0, `Aczel`=0, `Aczél`=0.
- `TauCeti` head `47b8dff129a7` (tree 53,037 blob paths, `truncated: true`): path hits {'aczel': 0}; code search `Aczel`=0.
- `lean-pool` head `ac8ee5c36e28` (tree 54,316 blob paths, `truncated: true`): path hits {'aczel': 0}; code search `Aczel`=0.
- `lemma` head `0ad2c2673cc5` (tree 38,549 blob paths, `truncated: true`): path hits {'aczel': 0}; code search `Aczel`=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated: true`): path hits {'aczel': 0}; code search `Aczel`=0.
- `open-math-agents` head `97cc9afcbfb7` (tree 54,967 blob paths, `truncated: true`): path hits {'aczel': 0}; code search `Aczel`=4.

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- lefttosolve2/open-math-agents statements/mo-485048.lean (53 lines, contains sorry; Richter-Aczel normal form), statements/mo-419900.lean (325 lines, contains sorry; Richter-Aczel reflection), proofs/mo-419900.lean (3508 lines, 0 banned; Richter-Aczel equivalence), statements/mo-265193.lean (149 lines, contains sorry; Aczel anti-foundation final coalgebra). All are set-theory/coalgebra results unrelated to Aczel's 1956 inequality.
- Out-of-gate context, not in the six gate repositories: jzilly/QuantumRelational (Lean 4 accompanying arXiv:2603.11900; tree 48 paths truncated=false; code search Aczel total 5 files) mentions Aczel's strict-t-norm representation theorem for the functional equation of continuous associative t-norms (QuantumRelational/Composite.lean 1308 lines; former axiom aczel_continuous_associative_is_mul, deleted; README.md, PAPER_MAPPING.md, scripts/DEPENDENCY_REPORT.md, QuantumRelational/AxiomCheck.lean). This is Aczel's functional-equation/t-norm theorem, not the 1956 reverse Cauchy-Schwarz inequality.

## Formal declaration

Locked statement in `Challenge.lean`:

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

The theorem is the locked Challenge statement `aczel_full`; it works for all n : ℕ including n = 0 and all signs of a₀,b₀. No helper definitions are needed beyond Mathlib.

## Proof method (summary)

proves `aczel_core` for nonnegative `a₀, b₀`: Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`), the algebraic gap identity `(a₀ b₀ - √A√B)^2 - (a₀^2-A)(b₀^2-B) = (a₀√B - b₀√A)^2`, monotonicity of the two gaps, and the equality case in the strict interior by forcing `C = √A√B`, `a₀√B = b₀√A` and then `∑ (a_i - c b_i)^2 = 0` with `c = a₀/b₀`; reduces `aczel_full_aux` to `aczel_core` by replacing `a₀,b₀` with `|a₀|,|b₀|` and `a,b` with sign-adjusted `a',b'`; verifies squares and the squared cross-difference are unchanged; transfers the equality characterization and converts the core proportionality `a₀ = c b₀, a = c b` to the Challenge's symmetric disjunction (using `c⁻¹` for the second branch).

## CI facts

- Certified at commit `9c8521006e02a36c70e9d249d04169faeaf5943a` by run <https://github.com/dp1x/frontier/actions/runs/52157834641>.
- Reject-sorry smoke run: dispatch 52155575846 (<https://github.com/dp1x/frontier/actions/runs/52155575846>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,258 (build log)
- comparator Solution build jobs: 18,255 (comparator log)
- lean4lean checked declarations: 12,676
- con-leche accepted declarations: 12,675
- con-ron accepted declarations: 12,675
- build log warning lines: 7
- comparator log warning lines: 7
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, Solution modules, `Solution.lean`), the intentional
  `Challenge.lean` `sorry`, and any linter unused-variable notice; no
  proof-logic warnings or deprecated-lemma warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external overlaps are disclosed above.
