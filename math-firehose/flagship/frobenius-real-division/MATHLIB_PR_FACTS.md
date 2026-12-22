# Mathlib upstream facts: Frobenius classification of real division algebras

**Facts only. This is not PR text.** Mathlib's 2026 AI policy requires the
human to write the Zulip thread / PR description / review comments. An agent
must not draft the prose that gets posted.

## Target and absence

- Target: **Q1361031** *Frobenius theorem (real division algebras)*;
  mathlib4 `docs/1000.yaml` entry has a title only, no `decl`/`decls`/`url`.
- Absence gate (2026-12-22):
  - GitHub repositories `Frobenius division algebra Lean`: `total=0`.
  - mathlib4 code search `Frobenius division`: 6 hits
    (`docs/1000.yaml`, `Algebra/Polynomial/Expand.lean`,
    `FieldTheory/PerfectClosure.lean`, `FieldTheory/Finite/Basic.lean`,
    `RingTheory/RootsOfUnity/PrimitiveRoots.lean`, `Analysis/Matrix/Normed.lean`);
    none states the classification.
  - mathlib4 open PRs `Frobenius division`: 5 hits, all unrelated
    (Frobenius rank inequality, `DistribLattice`, Meta notation, RelCWComplex,
    M-ideals).
  - LTS proofs index (`lefttosolve2/open-math-agents` `proofs/`, 70,602 paths):
    0 `frobenius` hits.

## The formalized declaration

```lean
theorem frobenius_real_division_algebra
    (D : Type*) [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D] :
    Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨
      Nonempty (D ≃ₐ[ℝ] Quaternion ℝ)
```

- Main proof entry: `Frobenius.frobenius_classification` in
  `Solution/Frobenius/Classification.lean`; `Solution/Frobenius/Main.lean`
  restates it at the root name.
- 539 Lean lines across `Solution/` (6 files); 0 `sorry`, 0 banned tokens
  (`math-firehose/lint.py`: `0 violation(s) in 6 file(s) checked`).

## Pin

- `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- Mathlib `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

## Kernel evidence

- CI: <https://github.com/dp1x/frontier/actions/runs/51051090349>
  (`flagship-verify`, commit `a36d5aa`, success).
- `lake comparator --config comparator.json --paranoid`: exit 0; accepted by
  Lean paranoid, `lean4lean` (52705 declarations), `nanoda`, `con-leche`
  (52704 declarations), `con-ron` (52704 declarations), Lean default.
- Axioms `⊆ {propext, Classical.choice, Quot.sound}`; no `sorryAx`.
- Build warnings: 5 total, all structural:
  - 4 × module-system notice for umbrella `import Mathlib`
    (`Challenge.lean` and `Solution/Frobenius/Basic.lean`, each built twice);
  - 1 × intentional `declaration uses sorry` in `Challenge.lean`.
  Solution files themselves: 0 warnings.

## Key lemmas (names as in the Solution)

- `Frobenius.minpoly_natDegree_le_two` (`Quadratic.lean`)
- `Frobenius.real_or_quadratic` (`Quadratic.lean`)
- `Frobenius.Dneg`, `Frobenius.Dpos`, `Frobenius.conjBy`,
  `Frobenius.isCompl_Dpos_Dneg` (`Trace.lean`)
- `Frobenius.Dpos_eq_span`, `Frobenius.Dneg_mul_mem_Dpos`,
  `Frobenius.exists_sq_eq_neg_smul_one`,
  `Frobenius.exists_sq_eq_neg_one_of_mem_Dneg`,
  `Frobenius.exists_eq_smul_add_smul_of_mem_Dneg`,
  `Frobenius.sub_half_sq`, `Frobenius.exists_sq_eq_neg_one_of_quadratic`
  (`Geometry.lean`)
- `Frobenius.exists_algEquiv_real_of_no_neg_one`,
  `Frobenius.exists_algEquiv_complex`,
  `Frobenius.exists_algEquiv_quaternion`, `Frobenius.frobenius_classification`
  (`Classification.lean`)

## Imports

- Currently `import Mathlib` (umbrella). No import minimization has been run;
  `lake exe shake` on CI would be required before an upstream proposal.

## Placement candidates (undecided)

- `Mathlib/Algebra/Quaternion.lean` (ring API of `Quaternion ℝ` lives there).
- `Mathlib/FieldTheory/Finite/Basic.lean` (finite-dimensional division algebra
  and `finrank` facts).
- A new file, e.g. under `Mathlib/Algebra/` or `Mathlib/FieldTheory/`.
  The actual placement is a reviewer decision.

## AI-assistance facts for the disclosure

- Harness: **OpenCode** (`opencode` agent runtime).
- Model of this polish session: **SubQ Savant 1.4 Free** (`opencode-go`).
  Earlier sessions that built the proof used other models; the full list must
  be read from the session records, not reconstructed here.
- mathlib4 has a **`LLM-generated`** label (verified in
  `.github/workflows/labels_from_comment.yml` at the pin); it is applied by
  commenting `LLM-generated` on the PR.
