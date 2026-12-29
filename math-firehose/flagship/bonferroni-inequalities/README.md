# Bonferroni inequalities (1936) of arbitrary order with exact binomial remainder (Lean 4 kernel-verified)

Flagship Lean project certifying the locked Challenge statement for Bonferroni inequalities with exact remainder
(`bonferroni_full`) with Lean 4.36.0 / Mathlib v4.36.0 on GitHub Actions
`ubuntu-latest`. Verification is CI-only under repository policy; no local Lean
compilation is evidence.

## Locked challenge (`Challenge.lean`)

```lean
import Mathlib

/-- The `r`-th inclusion-exclusion intersection sum `S_r = ∑_{|S|=r} |{x ∈ ⋃ A | ∀ i ∈ S, x ∈ A i}|`.
    For `r ≥ 1`, this equals `∑_{|S|=r} |⋂_{i ∈ S} A i|`. -/
def bonfSum {α : Type*} [DecidableEq α] {m : ℕ}
    (A : Fin m → Finset α) (r : ℕ) : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
    (((Finset.univ.biUnion A).filter fun x => ∀ i ∈ S, x ∈ A i).card : ℤ)

/-- Truncated alternating inclusion-exclusion sum of order `k`:
    `∑_{r = 1}^{k} (-1)^(r - 1) * S_r`. -/
def bonfPartial {α : Type*} [DecidableEq α] {m : ℕ}
    (A : Fin m → Finset α) (k : ℕ) : ℤ :=
  ∑ r ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (r - 1) * bonfSum A r

/-- **Bonferroni inequalities (1936)** with exact binomial remainder identity:
    for any finite family `A : Fin m → Finset α` and any `k : ℕ`, letting `d(x)` be
    the number of sets `A i` containing `x`:
    1. Exact remainder: `(-1)^k * (|⋃ A| - bonfPartial A k) = ∑_{x ∈ ⋃ A} C(d(x) - 1, k)`.
    2. Odd order `k`: `|⋃ A| ≤ bonfPartial A k`.
    3. Even order `k`: `bonfPartial A k ≤ |⋃ A|`. -/
theorem bonferroni_full {α : Type*} [DecidableEq α] {m : ℕ}
    (A : Fin m → Finset α) (k : ℕ) :
    let U := Finset.univ.biUnion A
    let d : α → ℕ := fun x => (Finset.univ.filter fun i : Fin m => x ∈ A i).card
    ((-1 : ℤ) ^ k * ((U.card : ℤ) - bonfPartial A k) =
      ∑ x ∈ U, (Nat.choose (d x - 1) k : ℤ)) ∧
    (Odd k → (U.card : ℤ) ≤ bonfPartial A k) ∧
    (Even k → bonfPartial A k ≤ (U.card : ℤ)) := by
  sorry
```

## Proof architecture

All Solution modules are at most 220 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`). The theorem is the locked Challenge statement
`bonferroni_full`; helper definitions are restated verbatim in
`Solution/Bonferroni/Helpers.lean` because the Solution cannot import
`Challenge`. The proof is classical; its exported axioms are exactly `propext`,
`Classical.choice`, and `Quot.sound`.

- `Solution/Bonferroni/Helpers.lean` (117 lines): restates root `bonfSum` and `bonfPartial`; proves the alternating binomial identity `(-1)^k * (1 - sum_{r=1}^k (-1)^(r-1) C(D,r)) = C(D-1,k)` by induction and the identity `bonfSum A r = sum_{x in U} C(d(x), r)` via filter/card counting and `Finset.card_powersetCard`.
- `Solution/Bonferroni/Main.lean` (63 lines): swaps summation order, applies the alternating binomial identity to each `x in U`, obtains the exact remainder identity `(-1)^k (|U| - bonfPartial A k) = sum_{x in U} C(d(x)-1, k)`, and derives the odd and even order bounds.
- `Solution.lean` (12 lines): root-namespace wrapper matching `Challenge.lean`.

For each x, the number of r-subsets S on which x contributes to S_r is C(d(x), r); swapping sums gives `bonfSum A r = sum_{x in U} C(d(x), r)`. The alternating binomial identity `(-1)^k (1 - sum_{r=1}^k (-1)^(r-1) C(D,r)) = C(D-1,k)` (proved by induction on k with `Nat.choose_succ_succ`) is then applied termwise for D = d(x) >= 1, giving the exact remainder `(-1)^k (|U| - bonfPartial A k) = sum_{x in U} C(d(x)-1,k)`. Since every binomial term is nonnegative, the sign of (-1)^k gives the odd/even order bounds.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52525443125> certifies commit `07885d4bff056c1227085d152661148f1ef9fe89` on `feat/math-firehose`:

- lake build jobs: 18,258 (build log)
- comparator Solution build jobs: 18,255 (comparator log)
- lean4lean checked declarations: 5,794
- con-leche accepted declarations: 5,793
- con-ron accepted declarations: 5,793
- build log warning lines: 5
- comparator log warning lines: 5
- exported axioms: `propext`, `Classical.choice`, `Quot.sound`
- all six kernels accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche`
  (`--verified`), `con-ron` (`--verified`), and Lean default;
- no `sorryAx` or introduced axioms; warning lines are module-system notices for
  umbrella `Mathlib` imports (`Challenge.lean`, Solution modules, `Solution.lean`),
  the intentional `Challenge.lean` `sorry` declaration, and any linter style or
  unused-variable notices (build/comparator logs each have 5 and
  5 warning lines respectively; no proof-logic warnings or
  deprecated-lemma warnings).

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-bonferroni-inequalities.yml --ref feat/math-firehose -f expect=accept
```

The reject-sorry smoke dispatch is 52521165600 (<https://github.com/dp1x/frontier/actions/runs/52521165600>): the
comparator rejected the sorry-stubbed solution with
`Illegal axiom detected: 'sorryAx'`.

## Live absence gate (2026-12-29T12:34:27Z)

Checked six repositories with the GitHub recursive tree API (recording each
`truncated` flag) plus targeted code search `repo:<owner>/<repo> <keyword>`
(recording result truncation flags), `docs/1000.yaml` at `v4.36.0` and
`master`, and open `mathlib4` PR/issue searches. tree and code_search truncated flags recorded; truncated retrieval is not proof of absence

- `mathlib4` head `bf6a63fdaf00` (tree 9,599 blob paths, `truncated:false`): path hits `{"bonferroni-inequalities": 0}`; code search Bonferroni=0.
- `TauCeti` head `400c973755de` (tree 53,248 blob paths, `truncated:true`): path hits `{"bonferroni-inequalities": 1}`; code search Bonferroni=4.
- `lean-pool` head `a3e4cc573623` (tree 54,285 blob paths, `truncated:true`): path hits `{"bonferroni-inequalities": 0}`; code search Bonferroni=9.
- `lemma` head `78409ec218eb` (tree 38,591 blob paths, `truncated:true`): path hits `{"bonferroni-inequalities": 0}`; code search Bonferroni=0.
- `atlas-lean` head `59c15124e53a` (tree 67,277 blob paths, `truncated:true`): path hits `{"bonferroni-inequalities": 0}`; code search Bonferroni=0.
- `open-math-agents` head `0359f9890b05` (tree 51,027 blob paths, `truncated:true`): path hits `{"bonferroni-inequalities": 0}`; code search Bonferroni=137 (truncated).
- `docs/1000.yaml` matches at `v4.36.0` and `master`: []; none is the
  target theorem.
- `mathlib4` open PR/issue queries: 2;
  all-zero flag: `false`.
- **External overlaps disclosed (not in Mathlib; no proof text copied):**
  - mathlib4: 0 tree path hits for Bonferroni (tree truncated=false); code search Bonferroni=0 (truncated=false); docs/1000.yaml at v4.36.0 and master 0 matches; 2 open PR/issue queries: `is:pr is:open` total 1 (PR #42446 'feat(Algebra/Order/Ring/Pow): bernoulli's inequality for a subtracted term', OPEN, mentions Bonferroni only as a statistics analogy in its prose; its single changed file is `Mathlib/Algebra/Order/Ring/Pow.lean` with no Bonferroni theorem), `is:issue` total 0.
  - TauCeti: 1 tree path hit `TauCeti/Combinatorics/Enumerative/Bonferroni.lean`; DISCLOSED EXTERNAL OVERLAP: that file proves the fixed-finite-set subset form (`Finset.sum_powerset_filter_card_le_neg_one_pow` and odd/even brackets), external (TauCeti, not mathlib4 or a mathlib4 PR), no proof text copied; code search Bonferroni=4 also hits `SelbergSieve/Legendre.lean` (first lower bound), `MeasureTheory/Measure/Real.lean` (first lower bound for measures), `Probability/BallsIntoBins/MultipleCovering.lean` (mention), all truncated=false; tree truncated=true.
  - lean-pool: 0 tree path hits; code search Bonferroni=9 (truncated=false), including `SharpSingularity/Prob/Moments.lean` (`bonferroni_choose`), `AsymptoticTrianglePacking/Internal/Tight/CoverProb.lean` (`measureReal_biUnion_ge_bonferroni`, second inequality), `OrdinaryChowla/Sieve/Model.lean` (even truncations), `SharpSingularity/Twin/Lemma12.lean` (Bonferroni sandwich), `DeadEnds/InclusionExclusion.lean`, `CoverWeight.lean`; all are special first/second-order or sieve instances, none is the general family-level arbitrary-order exact-remainder theorem; tree truncated=true.
  - math-proof/lemma: 0 tree path hits; code search Bonferroni=0 (truncated=false); tree truncated=true.
  - atlas-lean: 0 tree path hits; code search Bonferroni=0 (truncated=false); tree truncated=true.
  - open-math-agents: 0 tree path hits; code search Bonferroni=137 (truncated at 100; sampled paths are sieve/probabilistic statements and reductions such as Erdos238, Erdos848, OEIS A000928 that mention Bonferroni bounds), none sampled is the general arbitrary-order finite-family theorem; tree truncated=true.

This certification is of the locked Challenge statement via our own Solution;
it is not a claim of novelty or priority, and external overlaps are disclosed
above. External material was used only as overlap disclosure and was not copied.
