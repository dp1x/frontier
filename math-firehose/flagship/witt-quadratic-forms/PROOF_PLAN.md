# Flagship proof plan: Witt's extension theorem

Status: **complete.** Phase 25. Branch `feat/math-firehose`; location
`math-firehose/flagship/witt-quadratic-forms/`. This is a staging directory inside
`dp1x/frontier`; no standalone GitHub repository is created.

Result: `lake comparator --config comparator.json --paranoid` exits 0 on all six kernels
(run <https://github.com/dp1x/frontier/actions/runs/51431000532>, commit `30e4b6b`), axioms
`⊆ {propext, Classical.choice, Quot.sound}`.  The Solution is `sorry`-free.

## 1. Target theorem

`docs/1000.yaml` entry: **Q8028529** *Witt's theorem* (mathlib4 `docs/1000.yaml`, title only, no
`decl`/`decls`/`url`).  Wikidata Q8028529; en.wikipedia "Witt's theorem".

Informal statement (Witt 1937): let `V` be a finite-dimensional vector space over a field `K`
of characteristic `≠ 2`, equipped with a symmetric nondegenerate bilinear form `B`.  Every
isometry between two subspaces of `V` extends to an isometry of `V`.

Exact Lean statement (`Challenge.lean`):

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

## 2. Statement audit

- `B.IsSymm` and `B.Nondegenerate` exist at the pin
  (`Mathlib/LinearAlgebra/BilinearForm/Properties.lean`); `B.restrict`, `B.orthogonal`,
  `B.toDual` live in `BilinearForm/Basic.lean`, `Orthogonal.lean`.
- `[NeZero (2 : K)]` is exactly `char K ≠ 2`; it is needed both for reflections and for the
  polarization argument that an anisotropic vector exists in a nontrivial nondegenerate space.
- Edge cases:
  - `W₁ = ⊥`: then `W₂ = ⊥` and `g = id`.
  - `W₁ = ⊤`: then `W₂ = ⊤` and `g = f`.
  - `W₁` totally isotropic: `f` maps the radical onto the radical; handled by the radical
    extension step (§4.3), which adds a hyperbolic partner without changing the radical.
  - `W₁` degenerate with nonzero radical `W₁ ∩ W₁ᗮ`: same step; no case split on
    `x - z ∈ H ∩ Hᗮ` is needed because the induction is on `finrank V - finrank U`.

## 3. Absence gate (2026-12-23)

| check | query | verdict |
|---|---|---|
| GitHub repositories | `search/repositories?q=Witt+extension+quadratic+form+Lean` | `total=0` |
| mathlib4 code | `repo:leanprover-community/mathlib4 witt` | 40 hits, all `WittVector/*`, `BourbakiWitt.lean`, `docs/1000.yaml`, or unrelated (Lie algebra `Witt`, `MathlibTest`); `witt_extension` alone: `total=0` |
| mathlib4 open PRs | `repo:leanprover-community/mathlib4 is:pr is:open Witt` | 3 hits, none the extension theorem: #47361 (WittVector docs), #46693 (quadratic form base change), #42719 (totally isotropic dimension bound) |
| LTS proofs index | `witt` in the `proofs/` tree of `lefttosolve2/open-math-agents` | 0 hits in 86063 entries |

Parked `lefttosolve` PRs (read-only check): #327658, #327660, #331726, #331729 **merged**;
#331869 (LovaszConjecture dense variant) **open**.

## 4. Proof architecture

The proof works with the following workhorse statement (all subspaces allowed to be
degenerate):

```
WittStmt B :=
  ∀ (U : Submodule K V) (F : V →ₗ[K] V),
    (∀ y ∈ U, ∀ y' ∈ U, B (F y) (F y') = B y y') →
    (∀ y ∈ U, F y = 0 → y = 0) →
    ∃ g : V ≃ₗ[K] V, (∀ x y, B (g x) (g y) = B x y) ∧ ∀ y ∈ U, g y = F y
```

The final theorem follows by extending `f` to a linear map `F : V →ₗ[K] V` and applying
`WittStmt` to `U = W₁`: on `W₁`, `F = f` and `B (F x) (F y) = B (f x) (f y) = B x y`; injectivity
on `W₁` is inherited from the linear equivalence `f` and the subtype.

### 4.1 Reflections (`Reflection.lean`)

For symmetric `B` with `2 ≠ 0` and `a` anisotropic (`B a a ≠ 0`), the map

```
φ y = y - (2 * B a y / B a a) • a
```

is an involutive linear equivalence preserving `B` and fixing every `y` with `B a y = 0`.
It is `Module.reflection` (`Mathlib/LinearAlgebra/Reflection.lean`) for
`x = a`, `f = (2 / B a a) • B a`, which satisfies `f a = 2`; we prove preservation of `B` by
`field_simp; ring`.

### 4.2 Equal norms are conjugate (`Reflection.lean`)

If `B p p = B q q ≠ 0`, then an isometry sends `p` to `q`:

- if `B (p - q) (p - q) ≠ 0`, reflect in `p - q` (it sends `p ↦ q`);
- otherwise `B (p + q) (p + q) = 4 * B p p ≠ 0` because
  `B (p - q) (p - q) + B (p + q) (p + q) = 4 * B p p`; reflect in `p + q` (sends `p ↦ -q`),
  then in `q` (sends `-q ↦ q`).

### 4.3 Radical extension step (`Hyperbolic.lean`)

If `U` is degenerate, pick `0 ≠ u ∈ U` with `B u y = 0` for all `y ∈ U` (a radical vector).
Nondegeneracy of `B` gives `x` with `B u x = 1`.  Since `F` is injective on `U`, let `h` be a
left inverse of `F|_U`.  Choose `x₁` with `B x₁ w = B x (h w)`, then correct it to `x₂` with
`B x₂ x₂ = B x x` inside the affine line `x₁ + K • F u` (here `2 ≠ 0`).  Then

```
F' := F + (B u).smulRight (x₂ - F x),   U' := U ⊔ span x
```

satisfies `U < U'`, `F'|_U = F`, and `F'` is isometric and injective on `U'`.  The proof that
`F'` is isometric expands `z = y + a • x` and uses `B x₂ (F y) = B x y`,
`B x₂ x₂ = B x x` and `B u y = 0`.

### 4.4 Nondegenerate domain (`Extension.lean`)

If `(B.restrict U).Nondegenerate` and `U ≠ ⊥`, choose `u ∈ U` with `B u u ≠ 0` (from a nonzero
`u₀ ∈ U` and `B u₀ w ≠ 0`, considering `u₀`, `w`, `u₀ + w`).  By §4.2 pick an isometry `φ`
with `φ (F u) = u`, replace `F` by `F₁ = φ ∘ F` (so `F₁ u = u`), and let
`V' := B.orthogonal (K • u)`, which is nondegenerate (`restrict_nondegenerate_orthogonal_spanSingleton`)
and has smaller dimension.  Let `q v = v - (B u u)⁻¹ * B u v • u` be the projection onto `V'`
along `K • u`.  Applying the induction hypothesis to `V'` with the subspace `U ⊓ V'` and the
map `F'' := q ∘ F₁` gives an isometry `g'` of `V'`; glue it with the identity on `K • u` along
`V = V' ⊔ K • u` to obtain an isometry `g₀` of `V`, then `g₀.trans φ.symm` is the required
extension of `F`.

### 4.5 Double induction (`Extension.lean`)

`witt_aux`: strong induction on `n = finrank K V` (outer) and, for fixed `V`, strong induction
on `d = finrank K V - finrank K U` (inner).

- If `U` has zero radical: §4.4, whose recursive call is on `V'` with smaller dimension (outer
  hypothesis).
- Otherwise: §4.3 increases `finrank U` while keeping `V`, so `d` decreases (inner hypothesis).

All induction is well-founded; no fixed dimension is ever assumed.

## 5. Attribution

The proof architecture follows the Apache-2.0 licensed Lean development
`AxiomMath/LeanEval-solutions`, file
`cfsg/LeanEval/NikolovSegal/Inputs/APRForms27/FormsWitt.lean` (Witt section,
`witt_extend_step` / `witt_symm_nondeg` / `witt_aux`), specialized to symmetric forms in
characteristic `≠ 2`.  Our file re-derives it for `Challenge.lean`'s exact statement; the
proof is checked by the six-kernel comparator on CI, not by the provenance of the sketch.

## 6. Risks and fallbacks

| risk | mitigation |
|---|---|
| API drift vs. the pin (`Module.reflection`, `toDual`, projection lemmas) | every name is checked against the v4.36.0 sources before use; CI is the final check |
| no local Lean: slow feedback | the project is split into 4 files so a CI failure points at one layer; each file is kept small |
| degenerate-subspace bookkeeping | the radical step is a single lemma with an explicit `z = y + a • x` decomposition |
| statement is too strong / false edge case | edge cases audited in §2; if the comparator or kernel rejects, the exact blocker is recorded rather than weakening `Challenge.lean` |
