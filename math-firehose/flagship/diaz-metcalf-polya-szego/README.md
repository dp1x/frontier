# Discrete reverse Cauchy–Schwarz suite: Diaz–Metcalf, Pólya–Szegő, Kantorovich, Schweitzer, Cassels (Lean 4 kernel-verified)

Flagship Lean project certifying the locked Challenge statement for reverse Cauchy–Schwarz suite
(`reverse_cauchy_schwarz_suite`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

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

## Proof architecture

All Solution modules are at most 260 lines (below the 300-line hard cap; the
upgraded `preflight_flagship.py --strict-lean` static RSI scan reports 0
deprecated identifiers, 0 Phase 43–44 traps, and 0 modules over 260 lines).
There are zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
`implemented_by`, `extern`, or `decide := true` tokens in Solution. The theorem
is the locked Challenge statement `reverse_cauchy_schwarz_suite`; the proof is classical
and exports exactly `propext`, `Classical.choice`, and `Quot.sound`.

- `Solution/ReverseCS/Main.lean` (229 lines): proves the Diaz–Metcalf defect-sum inequality with equality characterization, a quadratic AM-GM conversion lemma, Pólya–Szegő, weighted Kantorovich, Schweitzer, weighted Cassels, and assembles `reverse_cauchy_schwarz_suite`.
- `Solution.lean` (32 lines): root-namespace wrapper matching `Challenge.lean`.

Sum the pointwise Diaz–Metcalf defect (b-m a)(M a-b) to get the inequality and sum-zero equality; derive Pólya–Szegő by applying Diaz–Metcalf to b with bounds m2/M1 ≤ b/a ≤ M2/m1; derive Kantorovich by substituting u=sqrt(w/x), v=sqrt(w x); derive Schweitzer as w=1; derive Cassels by substituting u=sqrt(w) b, v=sqrt(w) a and using m≤a/b≤M. A quadratic AM-GM lemma converts B+mM A≤(m+M)C into A B≤(m+M)^2/(4mM) C^2.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52541402861> certifies commit `8bbba42e87611a129985418e613d3f50f8349721` on `feat/math-firehose`:

- lake build jobs: 18,256 (build log)
- comparator Solution build jobs: 18,253 (comparator log)
- lean4lean checked declarations: 12,293
- con-leche accepted declarations: 12,292
- con-ron accepted declarations: 12,292
- build log warning lines: 14
- comparator log warning lines: 14
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices
  for the umbrella `Mathlib` imports (`Challenge.lean`, the Solution modules,
  `Solution.lean`), the intentional `Challenge.lean` `sorry` declaration, and
  linter style/unused-variable notices (build/comparator warning lines:
  14 and 14 respectively; no proof-logic warnings or
  deprecated-lemma warnings).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-diaz-metcalf-polya-szego.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke dispatch is 52539324125 (<https://github.com/dp1x/frontier/actions/runs/52539324125>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`.

## Live absence gate (2026-12-29T14:24:48Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. tree and code_search truncated flags recorded; truncated retrieval is not proof of absence

- `mathlib4` head `46fba80fd27f` (tree 9,600 blob paths, `truncated:false`): path hits `0`; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=18, Kantorovich=1.
- `TauCeti` head `6eb5ff9da9da` (tree 53,256 blob paths, `truncated:true`): path hits `44`; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=324 (truncated at 100), Kantorovich=90.
- `lean-pool` head `76d9169b5cbe` (tree 54,289 blob paths, `truncated:true`): path hits `7`; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=13, Kantorovich=13.
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `15`; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=6, Kantorovich=16.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `0`; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=0, Kantorovich=0.
- `open-math-agents` head `e5bd381560a1` (tree 51,022 blob paths, `truncated:true`): path hits `3`; code search Diaz-Metcalf=0, Polya-Szego=1, Schweitzer=8, Cassels=75, Kantorovich=35.
- `docs/1000.yaml` matches at `v4.36.0` and `master`: ["Pólya enumeration theorem", "Kantorovich theorem", "Szegő limit theorems"]; none is the
  target theorem.
- `mathlib4` open PR/issue queries: 10;
  all-zero flag: `false`.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
  - mathlib4: tree 9,600 blob paths (truncated=false), 0 path hits; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=18 (Dedekind domains/adeles/bibliography; truncated=false), Kantorovich=1 (docs/1000.yaml only; truncated=false); docs/1000.yaml at v4.36.0 and master matches title-only Pólya enumeration theorem, Kantorovich theorem, Szegő limit theorems; 10 open PR/issue queries: pr_open Kantorovich=5 (#47861/#47867/#47862/#47866/#47868, all MeasureTheory optimal-transport/Brenier/Gelbrich, not the discrete weighted inequality), all other queries 0.
  - TauCeti: tree 53,256 blob paths (truncated=true), 44 path hits; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=324 (truncated at 100), Kantorovich=90 (truncated=false); DISCLOSED EXTERNAL OVERLAP: TauCeti/Analysis/MeanInequalities/Kantorovich.lean proves finite weighted Kantorovich (`sum_mul_mul_sum_div_le_mul_sq`) plus measure form, and TauCeti/Analysis/Matrix/Kantorovich.lean derives matrix Kantorovich; direct overlap for clause 3 only, external (not mathlib4, not a mathlib4 PR), no proof text copied. Other hits include HardyLittlewoodPolya, Newton–Kantorovich, Riesz–Kantorovich, and optimal transport, not this suite.
  - lean-pool: tree 54,289 blob paths (truncated=true), 7 path hits; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=13, Kantorovich=13 (all truncated=false); sampled hits are Cassels number theory/adeles and Riesz–Kantorovich/optimal-transport/Newton–Kantorovich material; no discrete suite overlap found.
  - math-proof/lemma: tree 38,591 blob paths (truncated=true), 15 path hits; code search Diaz-Metcalf=0, Polya-Szego=0, Schweitzer=0, Cassels=6 (CasselsEmbedding/SkolemMahlerLech), Kantorovich=16 (Kantorovich optimal transport), all truncated=false; no suite overlap found.
  - atlas-lean: tree 67,277 blob paths (truncated=true), 0 path hits; all 5 code searches total 0 (truncated=false).
  - open-math-agents: tree 51,022 blob paths (truncated=true), 3 path hits (Erdos116 polya, Erdos254/283 cassels); code search Diaz-Metcalf=0, Polya-Szego=1, Schweitzer=8, Cassels=75, Kantorovich=35 (all truncated=false); sampled hits are number theory, reconstruction conjecture, and optimal transport, no suite proof found. Truncated retrieval is not proof of absence.

This certification is of the locked Challenge statement via our own Solution;
it is not a claim of novelty or priority, and external overlaps are disclosed
above. External material was used only as overlap disclosure and was not copied.
