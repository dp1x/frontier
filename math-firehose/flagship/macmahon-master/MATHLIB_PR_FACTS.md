# Mathlib upstream facts: MacMahon's Master Theorem

**Facts only. This is not PR text.** Mathlib's 2026 AI policy requires the
human to write the Zulip thread / PR description / review comments. An agent
must not draft the prose that gets posted.

## Target and absence

- Target: **Q6722024** *MacMahon Master theorem*; mathlib4 `docs/1000.yaml`
  entry has a title only, no `decl`/`decls`/`url`.
- Absence gate (recorded 2026-12-22, `PROOF_PLAN.md` §3):
  - GitHub repositories `MacMahon master theorem Lean`: `total=0`.
  - mathlib4 code search `MacMahon`: 1 hit, `docs/1000.yaml` (the target list
    itself).
  - mathlib4 open PRs `MacMahon`: `total=0`.
  - LTS proofs index (`lefttosolve2/open-math-agents` `proofs/`):
    0 `macmahon` hits.

## The formalized declaration

```lean
theorem macmahon_master {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (m : Fin n →₀ ℕ) :
    MvPowerSeries.coeff m
        (MvPowerSeries.invOfUnit
          (Matrix.det (1 - Matrix.diagonal
              (fun i => (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) *
            A.map MvPowerSeries.C)) 1)
      = MvPowerSeries.coeff m
          (∏ i, (∑ j, MvPowerSeries.C (A i j) * MvPowerSeries.X j) ^ (m i))
```

- Main proof entry: `MacMahon.macmahonSeries_eq_invOfUnit` in
  `Solution/MacMahon/Assembly.lean`; `Solution/MacMahon/Main.lean` declares the
  root-namespace theorem.
- `Solution/` has 9 files and 1886 Lean lines; 0 `sorry` and 0 banned tokens
  (`math-firehose/lint.py`: `0 violation(s) in 9 file(s) checked`).

## Pin

- `leanprover/lean4:v4.36.0`
  (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- Mathlib `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

## Kernel evidence

- CI: <https://github.com/dp1x/frontier/actions/runs/51302153073>
  (`flagship-macmahon`, commit `27fb44a`, success).
- `lake comparator --config comparator.json --paranoid`: exit 0; accepted by
  Lean paranoid, `lean4lean` (14629 declarations), `nanoda`, `con-leche`
  (14628 declarations), `con-ron` (14628 declarations), Lean default.
- Axioms `⊆ {propext, Classical.choice, Quot.sound}`; no `sorryAx`.
- Build warnings: 8 total, all cosmetic or structural:
  - 4 × module-system notice for umbrella `import Mathlib`
    (`Challenge.lean` and `Solution/MacMahon/Basic.lean`, each built twice);
  - 1 × intentional `declaration uses sorry` in `Challenge.lean`;
  - 3 × unused-section-variable lints in `Cycle.lean`.

## Key lemmas (names as in the Solution)

- `MacMahon.det_one_sub_eq_sum_submatrix`,
  `MacMahon.det_one_sub_diagonal_mul` (`DetExpand.lean`)
- `MacMahon.sum_pow_eq_sum`, `MacMahon.prod_pow_eq_sum`,
  `MacMahon.content`, `MacMahon.coeff_prod_pow` (`Words.lean`)
- `MacMahon.permOf`, `MacMahon.F`, `MacMahon.F_union_mul`,
  `MacMahon.sign_orbit`, `MacMahon.neg_one_pow_card_symmDiff`
  (`Cycle.lean`)
- `MacMahon.tau`, `MacMahon.sum_perm_words` (`Master.lean`)
- `MacMahon.sum_neg_one_pow_sgnR_eq_zero` (`Toggle.lean`)
- `MacMahon.coeff_masterDet_mul_eq_sum`,
  `MacMahon.masterDet_mul_macmahonSeries_eq_one`,
  `MacMahon.macmahonSeries_eq_invOfUnit` (`Assembly.lean`)

## Imports

- `Solution/MacMahon/Basic.lean` is the umbrella `import Mathlib`; no import
  minimization has been run. `lake exe shake` on CI would be required before
  an upstream proposal.

## Placement candidates (undecided)

- `Mathlib/RingTheory/MvPowerSeries/Inverse.lean` (the `invOfUnit` API).
- `Mathlib/LinearAlgebra/Matrix/Determinant/...` (principal-minor expansion is
  already used from `Charpoly/Coeff.lean`).
- A new file, e.g. under `Mathlib/RingTheory/MvPowerSeries/`.
  The actual placement is a reviewer decision.

## AI-assistance facts for the disclosure

- Harness: **OpenCode** (`opencode` agent runtime).
- Model of this session: **SubQ Savant 1.4 Free** (`opencode-go`).
  Earlier sessions that built the proof used other models; the full list must
  be read from the session records, not reconstructed here.
- mathlib4 has a **`LLM-generated`** label (verified in
  `.github/workflows/labels_from_comment.yml` at the pin); it is applied by
  commenting `LLM-generated` on the PR.
