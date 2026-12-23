# Mathlib upstream facts: Witt's extension theorem

**Facts only. This is not PR text.** Mathlib's 2026 AI policy requires the human to write the
Zulip thread / PR description / review comments. An agent must not draft the prose that gets
posted.

## Target and absence

- Target: **Q8028529** *Witt's theorem*; mathlib4 `docs/1000.yaml` entry has a title only, no
  `decl`/`decls`/`url`.
- Absence gate (recorded 2026-12-23, `PROOF_PLAN.md` §3):
  - GitHub repositories `Witt extension quadratic form Lean`: `total=0`.
  - mathlib4 code search `witt`: 40 hits, all `WittVector/*`, `BourbakiWitt.lean`,
    `docs/1000.yaml` (the target list itself), or unrelated (`Witt` Lie algebra, `MathlibTest`);
    `witt_extension` alone: `total=0`.
  - mathlib4 open PRs `Witt`: 3 hits, none the extension theorem
    (#47361 WittVector docs, #46693 quadratic-form base change, #42719 totally isotropic
    dimension bound).
  - LTS proofs index (`lefttosolve2/open-math-agents` `proofs/`): 0 `witt` hits in 86063
    entries.

## The formalized declaration

```lean
theorem witt_extension
    {K : Type*} [Field K] [NeZero (2 : K)]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hND : B.Nondegenerate)
    (W₁ W₂ : Submodule K V) (f : W₁ ≃ₗ[K] W₂)
    (hIso : ∀ x y : W₁, B (f x) (f y) = B x y) :
    ∃ g : V ≃ₗ[K] V, (∀ x y : V, B (g x) (g y) = B x y) ∧
      (∀ x : W₁, g x = f x)
```

- Main proof entry: `Witt.witt_extension_aux` in `Solution/Witt/Extension.lean`;
  `Solution/Witt/Main.lean` declares the root-namespace theorem.
- `Solution/` has 5 files and 523 Lean lines; 0 `sorry` and 0 banned tokens
  (`math-firehose/lint.py`: `0 violation(s) in 5 file(s) checked`).

## Pin

- `leanprover/lean4:v4.36.0`
  (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- Mathlib `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

## Kernel evidence

- CI: <https://github.com/dp1x/frontier/actions/runs/51431000532>
  (`flagship-witt`, commit `30e4b6b`, success).
- `lake comparator --config comparator.json --paranoid`: exit 0; accepted by
  Lean paranoid, `lean4lean` (26170 declarations), `nanoda`, `con-leche`
  (26169 declarations), `con-ron` (26169 declarations), Lean default.
- Axioms `⊆ {propext, Classical.choice, Quot.sound}`; no `sorryAx`.
- Build warnings: 16 total, all cosmetic or structural:
  - 4 × module-system notice for umbrella `import Mathlib`
    (`Challenge.lean` and `Solution/Witt/Basic.lean`, each built twice);
  - 1 × intentional `declaration uses sorry` in `Challenge.lean`;
  - 4 × `push_neg` deprecation;
  - 1 × `haveI` style hint;
  - 6 × unused-`simp`-argument lints.

## Key lemmas (names as in the Solution)

- `Witt.exists_reflection`, `Witt.exists_isometry_of_norm` (`Reflection.lean`)
- `Witt.witt_extend_step` (`Hyperbolic.lean`)
- `Witt.WittStmt`, `Witt.witt_symm_nondeg`, `Witt.witt_aux`, `Witt.witt_extension_aux`
  (`Extension.lean`)
- `witt_extension` (`Main.lean`)

## Imports

- `Solution/Witt/Basic.lean` is the umbrella `import Mathlib`; no import minimization has been
  run. `lake exe shake` on CI would be required before an upstream proposal.

## Placement candidates (undecided)

- `Mathlib/LinearAlgebra/BilinearForm/Orthogonal.lean` (orthogonal-complement API is already
  used from there).
- `Mathlib/LinearAlgebra/QuadraticForm/IsometryEquiv.lean` (isometry API nearby).
- A new file, e.g. `Mathlib/LinearAlgebra/BilinearForm/Witt.lean`.
  The actual placement is a reviewer decision.

## Reference implementation

The proof architecture was adapted from the Apache-2.0 licensed repository
`AxiomMath/LeanEval-solutions`, file
`cfsg/LeanEval/NikolovSegal/Inputs/APRForms27/FormsWitt.lean` (Witt section), specialized to
symmetric forms in characteristic `≠ 2`.  Mathlib policy on ported code and attribution is a
human/reviewer decision.

## AI-assistance facts for the disclosure

- Harness: **OpenCode** (`opencode` agent runtime).
- Model of this session: **SubQ Savant 1.4 Free** (`opencode-go`).
- mathlib4 has a **`LLM-generated`** label (verified in
  `.github/workflows/labels_from_comment.yml` at the pin); it is applied by commenting
  `LLM-generated` on the PR.
