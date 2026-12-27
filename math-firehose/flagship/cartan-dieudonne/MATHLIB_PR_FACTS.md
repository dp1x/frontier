# Mathlib upstream facts — Cartan–Dieudonné theorem

**Facts only. This is not PR text.** A human must write any Mathlib PR, review, or
Zulip prose and make any attribution or placement decision.

Collected 2026-12-26/27 via `gh api` / `curl.exe` (no web search tool).

## Target and absence in Mathlib

- `mathlib4` `docs/1000.yaml` (checked at `v4.36.0`, commit
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and at `master`): `Q2540738` has
  `title: Cartan–Dieudonné theorem` only, with no `decl`, `decls`, or `url` field.
- `mathlib4` recursive tree API at `master` (`8c9d7de22f76…`, 9,594 blob paths)
  returned `truncated: false`; the `v4.36.0` tree (9,498 blob paths) also returned
  `truncated: false`. No path named for Cartan–Dieudonné exists.
- `mathlib4` code search (`search/code`, all `incomplete_results: false`):
  - `Cartan`: 49 hits — Cartan matrices, Cartan subalgebras, Cartan involutions,
    Cartan–Hadamard/value-distribution files, `docs/references.bib`; none is the
    orthogonal-reflection theorem.
  - `Dieudonne`: 4 hits — `Mathlib/MeasureTheory/Constructions/Dieudonne.lean`,
    `docs/references.bib`, `Mathlib/LinearAlgebra/Transvection/Generation.lean`,
    `Mathlib/Algebra/Lie/InvariantForm.lean`.
  - `Dieudonné`: 8 hits — the above plus Witt-vector/isocrystal, `Modules/Tilde`,
    `Paracompact`, and `Mathlib/Analysis/InnerProductSpace/Projection/FiniteDimensional.lean`.
- Partial or different Mathlib results (not the locked theorem):
  - `Mathlib/Analysis/InnerProductSpace/Projection/FiniteDimensional.lean`
    proves `LinearIsometryEquiv.reflections_generate_dim` and
    `LinearIsometryEquiv.reflections_generate` for **real inner-product spaces only**
    (docstring calls this a special case of Cartan–Dieudonné).
  - `Mathlib/LinearAlgebra/Transvection/Generation.lean` develops Dieudonné's
    theorem on generation by transvections over division rings, not orthogonal
    reflections for symmetric bilinear forms.
- `mathlib4` open PRs (`search/issues`, `is:pr is:open`, all checked 2026-12-27):
  - exact phrase `Cartan-Dieudonné`: 0; `Cartan Dieudonne`: 0.
  - `Dieudonne`: 10 results; relevant open PRs are #33402 (`prove exceptional
    case in Dieudonné's theorem`, transvections), #33485 (`prove the third part
    of Dieudonné's theorem`), #33692 (`generation of the special linear group by
    transvections`). None proves Cartan–Dieudonné for orthogonal reflections.
- `mathlib4` issues: `Cartan-Dieudonné` 0; `Dieudonne` 1 (#10073, semisimple Lie
  algebra direct sum); no issue for the locked statement.
- No complete Lean 4 proof of the locked general statement was found in
  `mathlib4` or an open `mathlib4` PR.

## Live 4-check absence gate (2026-12-26/27)

Tree API results (default branches; counts are blob paths returned in that
single response):

| repository | head | paths returned | truncated |
|---|---|---|---|
| `leanprover-community/mathlib4` (master) | `8c9d7de22f76…` | 9,594 | `false` |
| `TauCetiProject/TauCeti` (main) | `3ce8edf40841…` | 53,034 | `true` |
| `LeanPool/lean-pool` (main) | `edea92f94676…` | 54,262 | `true` |
| `math-proof/lemma` (main) | `3b685ffbbe86…` | 38,732 | `true` |
| `facebookresearch/atlas-lean` (main) | `59c15124e53a…` | 67,277 | `true` |
| `lefttosolve2/open-math-agents` (main) | `6a5fc2d6e8ff…` | 58,052 | `true` |

Because five of six trees were truncated, targeted `search/code` queries were
run per repository and per keyword (raw results saved during the session):
`Cartan`, `Dieudonne`, `Dieudonné` (and MacWilliams/Hoffman/Wielandt for the
other Phase 31 targets).

- `TauCetiProject/TauCeti`: code search `Cartan` 2,460, `Dieudonne` 43,
  `Dieudonné` 339. Path hits include `TauCeti/LinearAlgebra/QuadraticForm/CartanDieudonne/Basic.lean`
  (516 lines, 0 banned tokens) and `TauCeti/LinearAlgebra/CliffordAlgebra/CartanDieudonne.lean`
  (83 lines, 0 banned tokens). **External duplicate disclosed:** the former proves
  `TauCeti.QuadraticMap.exists_reflectionOrthogonal_list_prod_eq` (every orthogonal
  transformation of a finite-dimensional nondegenerate quadratic space over a
  field with `NeZero (2 : K)` is a product of at most `finrank` reflections) and
  `subgroup_eq_top_of_reflection_mem`. Over a field of characteristic `≠ 2`,
  symmetric bilinear forms and quadratic forms are equivalent by polarization.
  This is a genuine external Lean 4 proof of the same theorem (in quadratic-form
  language), not in Mathlib, with no Mathlib PR. File header cites Lawson–
  Michelsohn, *Spin Geometry* (1989), Chapter I §2.
- `LeanPool/lean-pool`: path/code hits are unrelated Cartan decompositions,
  Bruhat–Tits, `Dart/Proofs/Injectivity/Dieudonne.lean` and similar; no proof of
  Cartan–Dieudonné for orthogonal reflections was identified. Tree truncated.
- `math-proof/lemma`: path hits (16) are Cartan matrices/Lie theory and Dieudonné
  modules/Honda–Witt; code search `Cartan` 144, `Dieudonne` 37, `Dieudonné` 1
  (`Theorem/Analysis/NormedSpace/KreinSmulian.lean`); no orthogonal-reflection
  theorem identified. Tree truncated.
- `facebookresearch/atlas-lean`: code search for `Cartan`, `Dieudonne`,
  `Dieudonné` returned 0 items; tree truncated (absence in the retrieved prefix
  is not proof of absence).
- `lefttosolve2/open-math-agents`: code search `Cartan` 698, `Dieudonne` 31,
  `Dieudonné` 33. Inspected statements concern Dieudonné modules/crystals,
  Dieudonné's infinite-dimensional ODE counterexamples, and Cartan bounds; no
  Cartan–Dieudonné orthogonal-reflection theorem identified. Tree truncated.

## Formal declaration

The locked statement is in `Challenge.lean`:

```lean
theorem cartan_dieudonne
    {K : Type*} [Field K] [NeZero (2 : K)]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hND : B.Nondegenerate)
    (g : V ≃ₗ[K] V) (hIso : ∀ x y : V, B (g x) (g y) = B x y) :
    ∃ l : List V, l.length ≤ Module.finrank K V ∧
      (∀ u ∈ l, B u u ≠ 0) ∧
      ∀ x : V, g x = l.foldr (fun u y => orthRefl B u y) x
```

Scope: all fields `K` with `2 ≠ 0` (including `𝔽₃` and every odd finite field
`𝔽_q`, `q = p^r`), all natural dimensions `n` (including `n = 0`), arbitrary
nondegenerate symmetric bilinear forms, and the sharp bound `≤ n` (the
4-dimensional exceptional `𝔽₂` case is excluded by `NeZero (2 : K)`).

## Proof method (summary)

1. `orthRefl B u` for anisotropic `u` is an involutive isometry with determinant
   `-1`; `Reflection.lean` also proves existence of anisotropic vectors and
   hyperbolic partners.
2. `Decomp.lean` defines `reflProd`, computes `det (reflProd B l) = (-1)^|l|`,
   restricts isometries fixing an anisotropic vector to its nondegenerate
   orthogonal complement, and computes determinants of unipotent maps with
   `(g - 1)^2 = 0` and of restrictions fixing a line.
3. `DimOne.lean` and `DimTwo.lean` handle dimensions 1 and 2 over all fields
   with `2 ≠ 0`; the 2-dimensional exceptional branch where `g v - v` is
   isotropic is treated with the `𝔽₃`-safe construction (reflection in
   `g v + v`, sign reversal, and the orthogonal complement of `g v + v`).
4. `NoFixed.lean` handles the no-anisotropic-fixed-vector / isotropic-difference
   case: a hyperbolic pair plus an anisotropic vector `z` in the orthogonal
   2-plane yields `B (g x - x) (g x - x) = 0` for all `x`; polarization gives a
   totally isotropic image; rank–nullity and `finrank_orthogonal` identify it
   with the orthogonal complement of the fixed space; `(g - 1)^2 = 0` yields
   `det g = 1` and proves `n` is even.
5. `Main.lean` runs strong induction on `n`. In the exceptional case, precomposing
   with one reflection makes the determinant `-1`; the remaining factor either
   fixes an anisotropic vector or lands in the reflection-difference case, where
   parity forces the sharp `≤ n` bound.

## External-overlap / attribution caveat

- An independent public Lean 4 formalization of Cartan–Dieudonné in
  quadratic-form language exists in `TauCetiProject/TauCeti`
  (`TauCeti/LinearAlgebra/QuadraticForm/CartanDieudonne/Basic.lean`, 516 lines,
  0 banned tokens). It is disclosed as an external duplicate; no Mathlib PR is
  open for it, and it is not in Mathlib.
- No proof text from TauCeti was copied into this project. The solution here is
  stated for symmetric bilinear forms, includes the `n = 0` / `n = 1` /
  `𝔽₃`-safe dimension-2 cases, and is verified against the locked statement
  with the same sharp bound.

## CI facts

- Certified at commit `cfc53e50bfd27f82b454b299b14e3446cb388882` by run
  <https://github.com/dp1x/frontier/actions/runs/52027955182> (`lake build`
  successful, 18,266 jobs; comparator Solution build 18,263 jobs).
- `lake comparator --config comparator.json --paranoid` exit 0; all six kernels
  accepted: Lean paranoid, `lean4lean` (27,021 declarations), `nanoda`,
  `con-leche` (27,020 declarations, `--verified`), `con-ron` (27,020
  declarations, `--verified`), Lean default.
- Comparator export lists only permitted axioms `propext`, `Classical.choice`,
  `Quot.sound`; zero `sorry` or introduced axioms in the Solution.
- Build/comparator log has 17 warning lines: Mathlib module-system notices,
  the intentional `Challenge.lean` sorry, one style suggestion and
  unused-simp-argument linter notices; zero proof-logic warnings.
- Verification was CI-only; no local Lean build is evidence.
- The public TauCeti proof in `TauCeti/LinearAlgebra/QuadraticForm/CartanDieudonne/Basic.lean`
  (516 lines, 0 banned tokens) was disclosed as an external duplicate; no
  proof text was copied and no Mathlib PR has been opened.
