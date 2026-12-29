# Mathlib upstream facts - reverse Cauchy–Schwarz suite

**Facts only. This is not PR text.** A human must write any Mathlib PR, review,
or Zulip prose and make any attribution or placement decision.

Collected 2026-12-29 via GitHub API (live absence gate recorded
2026-12-29T14:24:48Z).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches
  `["Pólya enumeration theorem", "Kantorovich theorem", "Szegő limit theorems"]`; none is the target theorem.
- `mathlib4` open PRs and issues (`search/issues`): 10
  queries for this target, all-zero flag
  `false`.
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. The live gate's six-repository tree/code results and
  truncation flags are recorded below and in `VERIFICATION.json`.

## Live absence gate (2026-12-29T14:24:48Z)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and open-math-agents
are `truncated: true` in the recursive API; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `46fba80fd27f` (tree 9,600 blob paths, `truncated:false`): path hits `0`; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=18, Kantorovich=1.
- `TauCeti` head `6eb5ff9da9da` (tree 53,256 blob paths, `truncated:true`): path hits `44`; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=324 (truncated at 100), Kantorovich=90.
- `lean-pool` head `76d9169b5cbe` (tree 54,289 blob paths, `truncated:true`): path hits `7`; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=13, Kantorovich=13.
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `15`; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=6, Kantorovich=16.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `0`; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=0, Kantorovich=0.
- `open-math-agents` head `e5bd381560a1` (tree 51,022 blob paths, `truncated:true`): path hits `3`; code search Diaz-Metcalf=0, Polya-Szego=1, Schweitzer=8, Cassels=75, Kantorovich=35.

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- mathlib4: tree 9,600 blob paths (truncated=false), 0 path hits; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=18 (Dedekind domains/adeles/bibliography; truncated=false), Kantorovich=1 (docs/1000.yaml only; truncated=false); docs/1000.yaml at v4.36.0 and master matches title-only Pólya enumeration theorem, Kantorovich theorem, Szegő limit theorems; 10 open PR/issue queries: pr_open Kantorovich=5 (#47861/#47867/#47862/#47866/#47868, all MeasureTheory optimal-transport/Brenier/Gelbrich, not the discrete weighted inequality), all other queries 0.
- TauCeti: tree 53,256 blob paths (truncated=true), 44 path hits; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=324 (truncated at 100), Kantorovich=90 (truncated=false); DISCLOSED EXTERNAL OVERLAP: TauCeti/Analysis/MeanInequalities/Kantorovich.lean proves finite weighted Kantorovich (`sum_mul_mul_sum_div_le_mul_sq`) plus measure form, and TauCeti/Analysis/Matrix/Kantorovich.lean derives matrix Kantorovich; direct overlap for clause 3 only, external (not mathlib4, not a mathlib4 PR), no proof text copied. Other hits include HardyLittlewoodPolya, Newton–Kantorovich, Riesz–Kantorovich, and optimal transport, not this suite.
- lean-pool: tree 54,289 blob paths (truncated=true), 7 path hits; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=13, Kantorovich=13 (all truncated=false); sampled hits are Cassels number theory/adeles and Riesz–Kantorovich/optimal-transport/Newton–Kantorovich material; no discrete suite overlap found.
- math-proof/lemma: tree 38,591 blob paths (truncated=true), 15 path hits; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=6 (CasselsEmbedding/SkolemMahlerLech), Kantorovich=16 (Kantorovich optimal transport), all truncated=false; no suite overlap found.
- atlas-lean: tree 67,277 blob paths (truncated=true), 0 path hits; all 5 code searches total 0 (truncated=false).
- open-math-agents: tree 51,022 blob paths (truncated=true), 3 path hits (Erdos116 polya, Erdos254/283 cassels); code search Diaz-Metcalf=0, Polya-Szego=1, Schweitzer=8, Cassels=75, Kantorovich=35 (all truncated=false); sampled hits are number theory, reconstruction conjecture, and optimal transport, no suite proof found. Truncated retrieval is not proof of absence.

## Formal declaration

Locked statement in `Challenge.lean`:

```lean
import Mathlib

/-- **Discrete reverse Cauchy–Schwarz suite:**
    1. Diaz–Metcalf (1963) inequality with exact equality characterization.
    2. Pólya–Szegő (1925) inequality.
    3. Kantorovich (1948) discrete inequality (weighted).
    4. Schweitzer (1914) inequality.
    5. Cassels (1951) weighted reverse Cauchy–Schwarz inequality. -/
theorem reverse_cauchy_schwarz_suite :
    (∀ {n : ℕ} (m M : ℝ) (a b : Fin n → ℝ),
      (∀ i : Fin n, 0 ≤ (b i - m * a i) * (M * a i - b i)) →
      (∑ i : Fin n, b i ^ 2) + m * M * (∑ i : Fin n, a i ^ 2) ≤
        (m + M) * (∑ i : Fin n, a i * b i) ∧
      ((∑ i : Fin n, b i ^ 2) + m * M * (∑ i : Fin n, a i ^ 2) =
        (m + M) * (∑ i : Fin n, a i * b i) ↔
        ∀ i : Fin n, b i = m * a i ∨ b i = M * a i)) ∧
    (∀ {n : ℕ} (m₁ M₁ m₂ M₂ : ℝ) (a b : Fin n → ℝ),
      0 < m₁ → 0 < m₂ →
      (∀ i : Fin n, m₁ ≤ a i ∧ a i ≤ M₁) →
      (∀ i : Fin n, m₂ ≤ b i ∧ b i ≤ M₂) →
      (∑ i : Fin n, a i ^ 2) * (∑ i : Fin n, b i ^ 2) ≤
        (M₁ * M₂ + m₁ * m₂) ^ 2 / (4 * m₁ * m₂ * M₁ * M₂) *
          (∑ i : Fin n, a i * b i) ^ 2) ∧
    (∀ {n : ℕ} (m M : ℝ) (w x : Fin n → ℝ),
      0 < m → (∀ i : Fin n, 0 ≤ w i) → (∀ i : Fin n, m ≤ x i ∧ x i ≤ M) →
      (∑ i : Fin n, w i * x i) * (∑ i : Fin n, w i / x i) ≤
        (m + M) ^ 2 / (4 * m * M) * (∑ i : Fin n, w i) ^ 2) ∧
    (∀ {n : ℕ} (m M : ℝ) (x : Fin n → ℝ),
      0 < m → (∀ i : Fin n, m ≤ x i ∧ x i ≤ M) →
      (∑ i : Fin n, x i) * (∑ i : Fin n, (x i)⁻¹) ≤
        (m + M) ^ 2 / (4 * m * M) * (n : ℝ) ^ 2) ∧
    (∀ {n : ℕ} (m M : ℝ) (w a b : Fin n → ℝ),
      0 < m → (∀ i : Fin n, 0 ≤ w i) → (∀ i : Fin n, 0 < b i) →
      (∀ i : Fin n, m ≤ a i / b i ∧ a i / b i ≤ M) →
      (∑ i : Fin n, w i * a i ^ 2) * (∑ i : Fin n, w i * b i ^ 2) ≤
        (m + M) ^ 2 / (4 * m * M) * (∑ i : Fin n, w i * a i * b i) ^ 2) := by
  sorry
```

The theorem is the locked Challenge statement `reverse_cauchy_schwarz_suite`. The proof is
classical and exports exactly `propext`, `Classical.choice`, and `Quot.sound`.

## Proof method (summary)

Sum the pointwise Diaz–Metcalf defect (b-m a)(M a-b) to get the inequality and sum-zero equality; derive Pólya–Szegő by applying Diaz–Metcalf to b with bounds m2/M1 ≤ b/a ≤ M2/m1; derive Kantorovich by substituting u=sqrt(w/x), v=sqrt(w x); derive Schweitzer as w=1; derive Cassels by substituting u=sqrt(w) b, v=sqrt(w) a and using m≤a/b≤M. A quadratic AM-GM lemma converts B+mM A≤(m+M)C into A B≤(m+M)^2/(4mM) C^2.

Solution modules:

- `Solution/ReverseCS/Main.lean` (229 lines)
- `Solution.lean` (32 lines)

## CI facts

- Certified at commit `8bbba42e87611a129985418e613d3f50f8349721` by run <https://github.com/dp1x/frontier/actions/runs/52541402861>.
- Reject-sorry smoke run: dispatch 52539324125 (<https://github.com/dp1x/frontier/actions/runs/52539324125>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,256 (build log)
- comparator Solution build jobs: 18,253 (comparator log)
- lean4lean checked declarations: 12,293
- con-leche accepted declarations: 12,292
- con-ron accepted declarations: 12,292
- build log warning lines: 14
- comparator log warning lines: 14
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, Solution modules, `Solution.lean`), the intentional
  `Challenge.lean` `sorry`, and linter style/unused-variable notices; no
  proof-logic warnings or deprecated-lemma warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external overlaps are disclosed above.
