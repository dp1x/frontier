# Fuchs's weighted Karamata inequality (1947, arbitrary real weights) (Lean 4 kernel-verified)

Flagship Lean project certifying the locked Challenge statement for Fuchs's weighted Karamata inequality
(`fuchs_karamata`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

```lean
import Mathlib

/-- **Fuchs's weighted Karamata inequality (1947):** for any convex function `f` on a set
    `s ⊆ ℝ`, any antitone vectors `p, q : Fin n → ℝ` with entries in `s`, and any
    *arbitrary real* weights `w : Fin n → ℝ` (positive, zero, or negative) such that all
    weighted prefix sums satisfy `∑_{i < k} wᵢ qᵢ ≤ ∑_{i < k} wᵢ pᵢ` with total equality
    `∑ wᵢ qᵢ = ∑ wᵢ pᵢ`, we have `∑ wᵢ f(qᵢ) ≤ ∑ wᵢ f(pᵢ)`. -/
theorem fuchs_karamata {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    (p q w : Fin n → ℝ)
    (hp_mem : ∀ i : Fin n, p i ∈ s) (hq_mem : ∀ i : Fin n, q i ∈ s)
    (hp_anti : Antitone p) (hq_anti : Antitone q)
    (hpref : ∀ k : ℕ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i * q i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i * p i)
    (htot : ∑ i : Fin n, w i * q i = ∑ i : Fin n, w i * p i) :
    ∑ i : Fin n, w i * f (q i) ≤ ∑ i : Fin n, w i * f (p i) := by
  sorry
```

## Proof architecture

All Solution modules are at most 260 lines (below the 300-line hard cap; the
upgraded `preflight_flagship.py --strict-lean` static RSI scan reports 0
deprecated identifiers, 0 Phase 43–44 traps, and 0 modules over 260 lines).
There are zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
`implemented_by`, `extern`, or `decide := true` tokens in Solution. The theorem
is the locked Challenge statement `fuchs_karamata`; the proof is classical
and exports exactly `propext`, `Classical.choice`, and `Quot.sound`.

- `Solution/Fuchs/Main.lean` (253 lines): proves convex slope monotonicity, ordered pair slope comparison, Abel summation by parts, and the mismatch-descent proof of Fuchs's arbitrary-real-weight Karamata inequality.
- `Solution.lean` (13 lines): root-namespace wrapper matching `Challenge.lean`.

Prove convex slope monotonicity on ordered triples (`convex_slope_triple`, `slope_mono_left`, `slope_mono_pair`). Remove indices where p=q; on the remaining ordered mismatch set of size m, set c_t=(f(p)-f(q))/(p-q) and d_t=w(p-q). Convexity and antitone hypotheses make c_t antitone; prefix dominance and total equality give nonnegative prefix sums of d and total sum 0. Abel summation expresses ∑ c_t d_t as a sum of nonnegative products, yielding the inequality.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52542089627> certifies commit `e891830cc992d4076def10dc217230fec90f78bc` on `feat/math-firehose`:

- lake build jobs: 18,256 (build log)
- comparator Solution build jobs: 18,253 (comparator log)
- lean4lean checked declarations: 8,784
- con-leche accepted declarations: 8,783
- con-ron accepted declarations: 8,783
- build log warning lines: 17
- comparator log warning lines: 17
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices
  for the umbrella `Mathlib` imports (`Challenge.lean`, the Solution modules,
  `Solution.lean`), the intentional `Challenge.lean` `sorry` declaration, and
  linter style/unused-variable notices (build/comparator warning lines:
  17 and 17 respectively; no proof-logic warnings or
  deprecated-lemma warnings).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-fuchs-karamata.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke dispatch is 52539330127 (<https://github.com/dp1x/frontier/actions/runs/52539330127>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`.

## Live absence gate (2026-12-29T14:24:48Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. tree and code_search truncated flags recorded; truncated retrieval is not proof of absence

- `mathlib4` head `46fba80fd27f` (tree 9,600 blob paths, `truncated:false`): path hits `0`; code search Fuchs=4, Karamata=0.
- `TauCeti` head `6eb5ff9da9da` (tree 53,256 blob paths, `truncated:true`): path hits `154`; code search Fuchs=401 (truncated at 100), Karamata=16.
- `lean-pool` head `76d9169b5cbe` (tree 54,289 blob paths, `truncated:true`): path hits `1`; code search Fuchs=15, Karamata=8.
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `0`; code search Fuchs=1, Karamata=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `0`; code search Fuchs=0, Karamata=0.
- `open-math-agents` head `e5bd381560a1` (tree 51,022 blob paths, `truncated:true`): path hits `2`; code search Fuchs=76, Karamata=23.
- `docs/1000.yaml` matches at `v4.36.0` and `master`: ["Fuchs's theorem"]; none is the
  target theorem.
- `mathlib4` open PR/issue queries: 4;
  all-zero flag: `true`.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
  - mathlib4: tree 9,600 blob paths (truncated=false), 0 path hits; code search Fuchs=4 (Algebra/Order/Group/Lattice, PosPart, docs/references.bib, docs/1000.yaml; truncated=false), Karamata=0; docs/1000.yaml at v4.36.0 and master matches title-only Fuchs's theorem; 4 open PR/issue queries all total 0.
  - TauCeti: tree 53,256 blob paths (truncated=true), 154 path hits (list capped at 80); code search Fuchs=401 (truncated at 100), Karamata=16 (truncated=false); DISCLOSED EXTERNAL OVERLAP: TauCeti/Analysis/Convex/HardyLittlewoodPolya.lean proves classical equal-weight Karamata inequality (`Majorizes.sum_le_sum_of_convexOn`) and its strict equality case, with TauCeti/Analysis/Convex/Majorization.lean supplying majorization; overlaps only the equal-weight special case, NOT arbitrary-real-weight Fuchs weights; external (not mathlib4, not a mathlib4 PR), no proof text copied. TauCeti/Analysis/Asymptotics/RegularVariation/Karamata.lean proves Karamata's theorem for regularly varying functions (distinct); Fuchsian/ODE Fuchs theorem hits are unrelated.
  - lean-pool: tree 54,289 blob paths (truncated=true), 1 path hit `LeanPool/Chudnovsky/PicardFuchs.lean`; code search Fuchs=15, Karamata=8 (truncated=false); sampled Karamata hits are regular variation and majorization comments (`RareSubtreePatterns/RegularVariation/Karamata.lean`, `DavisKahan/ForTauCeti/.../SchurHorn.lean`); no Fuchs weighted theorem found.
  - math-proof/lemma: tree 38,591 blob paths (truncated=true), 0 path hits; code search Fuchs=1 (`fuchsianGroup`), Karamata=0 (truncated=false); no overlap found.
  - atlas-lean: tree 67,277 blob paths (truncated=true), 0 path hits; Fuchs=0, Karamata=0 (truncated=false).
  - open-math-agents: tree 51,022 blob paths (truncated=true), 2 path hits (Erdos763 erdos_fuchs, fuchsian proposal); code search Fuchs=76, Karamata=23 (truncated=false); sampled hits are Erdős–Fuchs theorem, Fuchsian geometry, and majorization mentions; no Fuchs weighted inequality found. Truncated retrieval is not proof of absence.

This certification is of the locked Challenge statement via our own Solution;
it is not a claim of novelty or priority, and external overlaps are disclosed
above. External material was used only as overlap disclosure and was not copied.
