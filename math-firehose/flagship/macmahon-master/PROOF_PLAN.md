# Flagship blueprint: MacMahon's Master Theorem

Status: **complete.**  Phase 22 replaced the Good–Lagrange/residue route by a
fully elementary *functional-graph cycle-toggling* proof (no residues, no
derivatives, no `Field`/`CharZero` assumptions).  The Solution is `sorry`-free
and the comparator accepts it on all six kernels (Phase 24).
Branch: `feat/math-firehose`. Location: `math-firehose/flagship/macmahon-master/`.
This is a staging directory inside `dp1x/frontier`; no standalone GitHub repo is created.

## 1. Target theorem

`1000.yaml` entry: **Q6722024** *MacMahon Master theorem* (mathlib4 `docs/1000.yaml`,
title only, no `decl`/`decls`/`url`).  wikidata Q6722024; en.wikipedia
"MacMahon's master theorem".

Informal statement (MacMahon 1916): for a commutative-ring matrix
`A = (aᵢⱼ)` and non-negative integers `m₁, …, m_d`,

```
[x^m] ∏ᵢ (∑ⱼ aᵢⱼ xⱼ)^{mᵢ}  =  [x^m] 1 / det(I - diag(x) A).
```

Exact Lean statement (`Challenge.lean`, `R : Type*` universe-polymorphic):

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

`MvPowerSeries.invOfUnit φ u` is Mathlib's inverse of `φ` when
`constantCoeff φ = ↑u` (`Mathlib/RingTheory/MvPowerSeries/Inverse.lean`); here
`constantCoeff (det (1 - diag X * A.map C)) = det 1 = 1`
(`Solution/MacMahon/DetAux.lean`, M01), so `u = 1 : Rˣ` and the left-hand side is
the genuine power-series inverse.  The statement is total over every `CommRing R`
and every `n : ℕ` (including `n = 0`).

## 2. Hand sanity checks (done before locking `Challenge.lean`)

| case | LHS | RHS |
|---|---|---|
| `m = 0` | `1` | `constantCoeff (invOfUnit φ 1) = 1` |
| `n = 1`, `m = (m)` | `[xᵐ] (a x)ᵐ = aᵐ` | `[xᵐ] (1 - a x)⁻¹ = aᵐ` |
| `n = 2`, `m = (1,1)` | `[x₁x₂] (a₁₁x₁+a₁₂x₂)(a₂₁x₁+a₂₂x₂) = a₁₁a₂₂ + a₁₂a₂₁` | same |
| `n = 2`, `m = (2,2)` | `a₁₁²a₂₂² + 4a₁₁a₂₂a₁₂a₂₁ + a₁₂²a₂₁²` | same |

## 3. Dedup / absence gate (2026-12-22)

| check | query | verdict |
|---|---|---|
| repos | `search/repositories?q=MacMahon+master+theorem+Lean` | `total=0` |
| mathlib code | `repo:leanprover-community/mathlib4 MacMahon` | 1 hit: `docs/1000.yaml` (the target list itself) |
| mathlib open PRs | `repo:leanprover-community/mathlib4 is:pr is:open MacMahon` | `total=0` |
| LTS proofs index | `macmahon` in `proofs/` tree of `lefttosolve2/open-math-agents` | 0 hits |

## 4. Proof route (Phase 22): cycle-toggling involution

Write `X = diag x`, and define the candidate inverse directly as the series whose
`m`-th coefficient is the right-hand side of the theorem:

```lean
def macmahonSeries (A : Matrix (Fin n) (Fin n) R) : MvPowerSeries (Fin n) R :=
  fun m => MvPowerSeries.coeff m
    (∏ i : Fin n, (∑ j : Fin n, MvPowerSeries.C (A i j) * MvPowerSeries.X j) ^ (m i))
```

The theorem is then `macmahonSeries A = invOfUnit φ 1`, which follows from
`φ * macmahonSeries A = 1` (both are inverses of `φ`).

### 4.1 Reduction to a finite coefficient identity

Let `C m := [xᵐ] ∏ᵢ (∑ⱼ Aᵢⱼ xⱼ)^{mᵢ}` and `G := ∑ₘ C m · xᵐ`.  Using
`MvPowerSeries.coeff_mul` and the principal-minor expansion

```
det (1 - X A) = ∑_{S} (-1)^{|S|} det (A_S) · x^S ,      A_S = A restricted to S,
```

the coefficient of `xᵐ` in `φ · G` is

```
∑_{S ⊆ supp m} (-1)^{|S|} det (A_S) · C (m - 1_S)
```

(`1_S` is the indicator of `S`).  So it suffices to prove

```
∑_{S ⊆ supp m} (-1)^{|S|} det (A_S) · C (m - 1_S) = if m = 0 then 1 else 0 .   (★)
```

### 4.2 Expansion into darts

`det (A_S) = ∑_{σ ∈ Perm S} sign σ ∏_{i ∈ S} A i (σ i)`, and

```
C k = ∑_{W : (i) → Fin (k i) → V} [content W = k] · ∏_{i, d} A i (W i d),
```

where `content W j = #{darts d : W d = j}` counts the heads at `j`.  Hence the
left-hand side of (★) is a signed sum over triples `(S, σ, W)` with
`S ⊆ supp m`, `σ ∈ Perm S`, `content W = m - 1_S`, weighted by
`(-1)^{|S|} sign σ · ∏ A` over all edges.

### 4.3 The toggle

For such a triple, append the σ-letters to the words: `V_i := W_i ++ [σ i]` for
`i ∈ S`, `V_i := W_i` otherwise.  Then `content V = m`, and `S` is exactly a
union of cycles of the "last letter" map `τ_V i := V_i (last)`.  Conversely, given
`V` of content `m`, a subset `S` arises iff `S` is a union of cycles of `τ_V`, and
then `σ = τ_V|_S` and `W_i =` prefix of `V_i` are determined.  The weight equals
`∏_{i,d} A i (V i d)`, the same for every `S` in the fibre, so

```
(★) = ∑_{V : content V = m} (∏ A) · ∑_{S union of τ_V-cycles} (-1)^{|S|} sign (τ_V|_S).
```

### 4.4 Cancellation

Let `T = supp m ≠ ∅` and `τ := τ_V : T → T`.  Choose one cycle `C` of `τ`
(nonempty, `C.image τ = C`) and toggle `S ↦ S ∆ C` on unions of cycles.  This is
an involution, and for a union of cycles `S`:

```
(-1)^{|S∆C|} sign (τ|_{S∆C}) = - (-1)^{|S|} sign (τ|_S),
```

because `τ|_{S∆C} = τ|_S · τ|_C` (the cycles are disjoint) and
`(-1)^{|C|} sign (τ|_C) = -1` for a single cycle.  Therefore the inner sum
vanishes, and so does (★) for `m ≠ 0`.  For `m = 0` only `S = ∅` survives and the
value is `1`.

### 4.5 Lean formalization status

| node | statement | status |
|---|---|---|
| W1 | multinomial expansion `∏ᵢ (∑ⱼ f i j)^{mᵢ} = ∑_{g} ∏ᵢ ∏_d f i (g i d)` | **proved** (`Words.lean`) |
| W2 | `content` and `∏ X = ∏ X j ^ content j` | **proved** (`Words.lean`) |
| W3 | `coeff m (∏ᵢ (∑ⱼ C (A i j) X j)^{mᵢ}) = ∑_W [content W = m] ∏ A` | **proved** (`Words.lean`) |
| D1 | principal-minor expansion of `det (1 - B)` | **proved** (`DetExpand.lean`, from `Matrix.coeff_det_one_add_X_smul_eq_sum_minors`) |
| D2 | specialization `det (1 - diag X · A.map C)` | **proved** (`DetExpand.lean`) |
| M1 | one/`content` bookkeeping over a general finite vertex type | **proved** (`Cycle.lean`) |
| M2 | a self-map of a nonempty finite type has a cycle; minimal period, orbit list | **proved** (`Cycle.lean`) |
| M3 | sign of the induced permutation of a cycle: `(-1)^|C| * sign = -1` | **proved** (`Cycle.lean`) |
| M4 | the toggle is an involution on unions of cycles | **proved** (`Toggle.lean`, `sum_neg_one_pow_sgnR_eq_zero`) |
| M5 | reindexing `(S, σ, W) ↔ (V, S)` | **proved** (`Master.lean`, `sum_perm_words`) |
| M6 | assembly `φ * macmahonSeries = 1` and `Challenge` statement | **proved** (`Assembly.lean`, `Main.lean`) |

All nodes are proved.  `Solution/MacMahon/Toggle.lean` contains the cycle
toggle (M4), `Solution/MacMahon/Assembly.lean` the coefficient comparison and
the inverse identification (M6), and `Solution/MacMahon/Main.lean` the
statement matching `Challenge.lean`.  The Solution contains no `sorry` and no
banned token; `lake comparator --config comparator.json --paranoid` accepts it
on all six kernels with axioms `⊆ {propext, Classical.choice, Quot.sound}`.

## 5. Mathlib inventory at the pin (checked 2026-12-22 via Loogle)

- `MvPowerSeries.coeff_mul`, `coeff_C_mul`, `coeff_X_pow`, `coeff_monomial`,
  `coeff_prod`, `prod_monomial`, `monomial_pow` (`Mathlib/RingTheory/MvPowerSeries/Basic.lean`).
- `MvPowerSeries.invOfUnit`, `mul_invOfUnit`, `invOfUnit_mul`, `constantCoeff_invOfUnit`
  (`Mathlib/RingTheory/MvPowerSeries/Inverse.lean`).
- `Matrix.coeff_det_one_add_X_smul_eq_sum_minors` and `charpoly_coeff_eq_sum_minors`
  (`Mathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean`).
- `Matrix.det_apply`, `det_apply'`, `det_mul`, `det_neg`, `det_diagonal`, `det_map`,
  `RingHom.map_det` (`Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`).
- `Equiv.Perm.sign`, `sign_mul`, `sign_swap`, `sign_ofSubtype`, `sign_subtypePerm`,
  `sign_eq_sign_of_equiv` (`Mathlib/GroupTheory/Perm/Sign.lean`);
  `Equiv.Perm.IsCycle.sign` (`Mathlib/GroupTheory/Perm/Cycle/Basic.lean`);
  `List.formPerm`, `formPerm_cons_cons`, `formPerm_apply_getElem`
  (`Mathlib/GroupTheory/Perm/List.lean`).

## 6. Risks

| risk | mitigation |
|---|---|
| dependent `Fin (m i - 1_S i)` bookkeeping in the reindexing (M5) | work with full-length words `V` and take prefixes; keep all casts `Fin`-level |
| sign of the cycle permutation (M3) | identify `ofSubtype (permOf C)` with `List.formPerm` of the orbit list, then use `formPerm_cons_cons` and `sign_swap` |
| time budget | the theorem stays `sorry` until every node is closed |
