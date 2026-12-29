# Mathlib upstream facts - Fuchs's weighted Karamata inequality

**Facts only. This is not PR text.** A human must write any Mathlib PR, review,
or Zulip prose and make any attribution or placement decision.

Collected 2026-12-29 via GitHub API (live absence gate recorded
2026-12-29T14:24:48Z).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: matches
  `["Fuchs's theorem"]`; none is the target theorem.
- `mathlib4` open PRs and issues (`search/issues`): 4
  queries for this target, all-zero flag
  `true`.
- No complete Lean 4 proof of the locked statement was found in `mathlib4` or
  an open `mathlib4` PR. The live gate's six-repository tree/code results and
  truncation flags are recorded below and in `VERIFICATION.json`.

## Live absence gate (2026-12-29T14:24:48Z)

Trees for TauCeti, LeanPool, math-proof/lemma, atlas-lean, and open-math-agents
are `truncated: true` in the recursive API; targeted `search/code` queries were
run per repository and result truncation flags recorded:

- `mathlib4` head `46fba80fd27f` (tree 9,600 blob paths, `truncated:false`): path hits `0`; code search Fuchs=4, Karamata=0.
- `TauCeti` head `6eb5ff9da9da` (tree 53,256 blob paths, `truncated:true`): path hits `154`; code search Fuchs=401 (truncated at 100), Karamata=16.
- `lean-pool` head `76d9169b5cbe` (tree 54,289 blob paths, `truncated:true`): path hits `1`; code search Fuchs=15, Karamata=8.
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `0`; code search Fuchs=1, Karamata=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `0`; code search Fuchs=0, Karamata=0.
- `open-math-agents` head `e5bd381560a1` (tree 51,022 blob paths, `truncated:true`): path hits `2`; code search Fuchs=76, Karamata=23.

**External overlaps disclosed (not in Mathlib; no proof text copied):**
- mathlib4: tree 9,600 blob paths (truncated=false), 0 path hits; code search Fuchs=4 (Algebra/Order/Group/Lattice, PosPart, docs/references.bib, docs/1000.yaml; truncated=false), Karamata=0; docs/1000.yaml at v4.36.0 and master matches title-only Fuchs's theorem; 4 open PR/issue queries all total 0.
- TauCeti: tree 53,256 blob paths (truncated=true), 154 path hits (list capped at 80); code search Fuchs=401 (truncated at 100), Karamata=16 (truncated=false); DISCLOSED EXTERNAL OVERLAP: TauCeti/Analysis/Convex/HardyLittlewoodPolya.lean proves classical equal-weight Karamata inequality (`Majorizes.sum_le_sum_of_convexOn`) and its strict equality case, with TauCeti/Analysis/Convex/Majorization.lean supplying majorization; overlaps only the equal-weight special case, NOT arbitrary-real-weight Fuchs weights; external (not mathlib4, not a mathlib4 PR), no proof text copied. TauCeti/Analysis/Asymptotics/RegularVariation/Karamata.lean proves Karamata's theorem for regularly varying functions (distinct); Fuchsian/ODE Fuchs theorem hits are unrelated.
- lean-pool: tree 54,289 blob paths (truncated=true), 1 path hit `LeanPool/Chudnovsky/PicardFuchs.lean`; code search Fuchs=15, Karamata=8 (truncated=false); sampled Karamata hits are regular variation and majorization comments (`RareSubtreePatterns/RegularVariation/Karamata.lean`, `DavisKahan/ForTauCeti/.../SchurHorn.lean`); no Fuchs weighted theorem found.
- math-proof/lemma: tree 38,591 blob paths (truncated=true), 0 path hits; code search Fuchs=1 (`fuchsianGroup`), Karamata=0 (truncated=false); no overlap found.
- atlas-lean: tree 67,277 blob paths (truncated=true), 0 path hits; Fuchs=0, Karamata=0 (truncated=false).
- open-math-agents: tree 51,022 blob paths (truncated=true), 2 path hits (Erdos763 erdos_fuchs, fuchsian proposal); code search Fuchs=76, Karamata=23 (truncated=false); sampled hits are Erdős–Fuchs theorem, Fuchsian geometry, and majorization mentions; no Fuchs weighted inequality found. Truncated retrieval is not proof of absence.

## Formal declaration

Locked statement in `Challenge.lean`:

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

The theorem is the locked Challenge statement `fuchs_karamata`. The proof is
classical and exports exactly `propext`, `Classical.choice`, and `Quot.sound`.

## Proof method (summary)

Prove convex slope monotonicity on ordered triples (`convex_slope_triple`, `slope_mono_left`, `slope_mono_pair`). Remove indices where p=q; on the remaining ordered mismatch set of size m, set c_t=(f(p)-f(q))/(p-q) and d_t=w(p-q). Convexity and antitone hypotheses make c_t antitone; prefix dominance and total equality give nonnegative prefix sums of d and total sum 0. Abel summation expresses ∑ c_t d_t as a sum of nonnegative products, yielding the inequality.

Solution modules:

- `Solution/Fuchs/Main.lean` (253 lines)
- `Solution.lean` (13 lines)

## CI facts

- Certified at commit `e891830cc992d4076def10dc217230fec90f78bc` by run <https://github.com/dp1x/frontier/actions/runs/52542089627>.
- Reject-sorry smoke run: dispatch 52539330127 (<https://github.com/dp1x/frontier/actions/runs/52539330127>), comparator
  reported `Illegal axiom detected: 'sorryAx'`.
- lake build jobs: 18,256 (build log)
- comparator Solution build jobs: 18,253 (comparator log)
- lean4lean checked declarations: 8,784
- con-leche accepted declarations: 8,783
- con-ron accepted declarations: 8,783
- build log warning lines: 17
- comparator log warning lines: 17
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- Comparator exit 0; all six kernels accepted.
- Warning lines are module-system notices for umbrella `Mathlib` imports
  (`Challenge.lean`, Solution modules, `Solution.lean`), the intentional
  `Challenge.lean` `sorry`, and linter style/unused-variable notices; no
  proof-logic warnings or deprecated-lemma warnings.
- Verification was CI-only; no local Lean build is evidence.
- This certification is not independent human review and not a priority claim;
  external overlaps are disclosed above.
