# Cartan–Dieudonné theorem (1938) — orthogonal reflections

Flagship Lean project for the Cartan–Dieudonné theorem: every isometry of a
finite-dimensional nondegenerate symmetric bilinear space over a field `K` with
`2 ≠ 0` (all characteristics except `2`, including `𝔽₃` and every odd finite
field `𝔽_q`) is a product of at most `n = Module.finrank K V` orthogonal
reflections.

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

`orthRefl B u x = x - ((2 / B u u) * B x u) • u` is reflection across the
hyperplane orthogonal to an anisotropic vector `u` (`B u u ≠ 0`).

## Proof architecture

All Solution modules are below 300 lines (zero `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, or
`decide := true`):

- `Solution/CartanDieudonne/Reflection.lean` (213 lines): linear formula,
  involutivity, the isometry property, action on `u` and on `uᗮ`, determinant
  `-1` of `orthRefl B u` (via the `K∙u × uᗮ` decomposition), the equal-norm
  reflection lemma `orthRefl_sub_apply`, existence of anisotropic vectors, and
  existence of hyperbolic partners for nonzero isotropic vectors.
- `Solution/CartanDieudonne/Decomp.lean` (282 lines): `reflProd` and its
  determinant `(-1)^|l|`, restriction of an isometry fixing an anisotropic
  vector to its nondegenerate orthogonal complement
  (`orthogonal_complement_data`, `exists_restrict_isometry`), lifting a
  factorization from the orthogonal complement (`reflProd_lift_eq`), and the
  determinant of a map fixing a line (`det_eq_det_restrict_of_fixes`) and of a
  unipotent map with `(g - id)^2 = 0` (`det_eq_one_of_isNilpotent_sub`).
- `Solution/CartanDieudonne/DimOne.lean` (73 lines): dimension one; an isometry
  is the identity or a single reflection.
- `Solution/CartanDieudonne/DimTwo.lean` (295 lines): dimension two over all
  fields with `2 ≠ 0`. Includes the `𝔽₃`-safe branch where `g v - v` is
  isotropic: `u₁ = g v + v` is anisotropic, `k = τ_v ∘ τ_{u₁} ∘ g` fixes `v`,
  and either `k = id` (`g = τ_{u₁} ∘ τ_v`), or `k = τ_e` with `e ∈ vᗮ`, in
  which case `τ_v ∘ τ_e = -id` and `g = -τ_{u₁} = τ_w` for an anisotropic
  `w ∈ u₁ᗮ` (a single reflection).
- `Solution/CartanDieudonne/NoFixed.lean` (281 lines): the exceptional case with
  no anisotropic fixed vector and isotropic displacement on every anisotropic
  vector. A hyperbolic pair and an anisotropic vector `z` in the orthogonal
  2-plane prove `B (g x - x) (g x - x) = 0` for all `x`; polarization makes the
  image `g - id` totally isotropic; rank–nullity plus `finrank_orthogonal`
  identify `range (g - id)` with `Fix(g)ᗮ`; dimension counting forces
  `Fix(g) = Fix(g)ᗮ` (hence even dimension) and `det g = 1`.
- `Solution/CartanDieudonne/Main.lean` (300 lines): strong induction on
  `Module.finrank K V`. Dimension `0`, `1`, `2` are handled by the first three
  modules; in higher dimensions the cases are (A) an anisotropic fixed vector,
  (B) an anisotropic displacement `g v - v`, and (C) the exceptional case,
  where precomposing with one reflection has determinant `-1` and reduces to
  case (A) or (B); in case (B) the determinant `1` of the auxiliary isometry
  and parity force the sharp `≤ n` bound.
- `Solution.lean` (12 lines): root-namespace wrapper matching `Challenge.lean`.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/52027955182> certifies commit
`cfc53e50bfd27f82b454b299b14e3446cb388882` on `feat/math-firehose`:

- `lake build` successful (18,266 jobs; the comparator's Solution build ran
  18,263 jobs);
- `lake comparator --config comparator.json --paranoid` exit 0;
- all six kernels accept: Lean paranoid, `lean4lean` (27,021 declarations),
  `nanoda`, `con-leche` (27,020 declarations, `--verified`), `con-ron`
  (27,020 declarations, `--verified`), and Lean default;
- exported constants contain only the permitted axioms `propext`,
  `Classical.choice`, `Quot.sound`; no `sorry` or introduced axiom in the
  Solution;
- 17 warning lines in the build/comparator log: module-system notices for
  umbrella `Mathlib` imports, the intentional `Challenge.lean` sorry, one
  style suggestion (`haveI` vs `have`), and unused-simp-argument linter
  notices; zero proof-logic warnings.

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-cartan-dieudonne.yml --ref feat/math-firehose -f expect=accept
```

## Step 0 live absence findings (2026-12-26/27)

- `mathlib4` `docs/1000.yaml` at `v4.36.0` and `master`: `Q2540738` is
  `title: Cartan–Dieudonné theorem` only, no `decl`, `decls`, or `url`.
- `mathlib4` tree API at `master` (9,594 blob paths) and `v4.36.0` (9,498
  paths): `truncated: false`; no Cartan–Dieudonné file.
- `mathlib4` code search: `Cartan` 49 hits (Cartan matrices/Lie theory/Cartan
  involutions/Cartan–Hadamard); `Dieudonne` 4 hits; `Dieudonné` 8 hits. Partial
  Mathlib results: `LinearIsometryEquiv.reflections_generate_dim` (real
  inner-product spaces only) and `Transvection/Generation.lean` (Dieudonné's
  transvection theorem, not orthogonal reflections).
- `mathlib4` open PRs/issues: exact `Cartan-Dieudonné` / `Cartan Dieudonne`
  0; `Dieudonne` PRs are the transvection-generation PRs (#33402, #33485,
  #33692); issues 1 unrelated (#10073). No open PR or issue proves the locked
  statement.
- Live gate: `TauCetiProject/TauCeti` (tree truncated at 53,034 paths; code
  search 2,460/43/339) contains an external Lean 4 proof in quadratic-form
  language, `TauCeti/LinearAlgebra/QuadraticForm/CartanDieudonne/Basic.lean`
  (516 lines, 0 banned tokens, `exists_reflectionOrthogonal_list_prod_eq` with
  sharp `≤ finrank` bound and `subgroup_eq_top_of_reflection_mem`); disclosed
  as an external duplicate. `LeanPool/lean-pool` (54,262 paths, truncated),
  `math-proof/lemma` (38,732, truncated), `facebookresearch/atlas-lean`
  (67,277, truncated), and `lefttosolve2/open-math-agents` (58,052, truncated)
  were also queried with targeted code search; no other proof of this theorem
  was identified in the retrieved hits.

## References

- É. Cartan, *La théorie des groupes finis et continus et la géométrie
  différentielle*, Gauthier-Villars (1937/1938); J. Dieudonné, *Sur les
  générateurs des groupes classiques*, Summa Brasil. Math. 3 (1955), 149–179.
- H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University
  Press (1989), Chapter I §2 (reference cited by the external TauCeti proof).
