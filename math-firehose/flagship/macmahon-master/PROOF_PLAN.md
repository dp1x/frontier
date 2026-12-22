# Flagship blueprint: MacMahon's Master Theorem

Status: **scaffold only.** No proof yet; `Solution/MacMahon/Main.lean` is a
`sorry` stub and CI runs the comparator with `expect: reject-sorry`.
Branch: `feat/math-firehose`. Location: `math-firehose/flagship/macmahon-master/`.
This is a staging directory inside `dp1x/frontier`; no standalone GitHub repo is created.

## 1. Target theorem

`1000.yaml` entry: **Q6722024** *MacMahon Master theorem* (mathlib4 `docs/1000.yaml`,
title only, no `decl`/`decls`/`url`).  wikidata Q6722024; en.wikipedia
"MacMahon's master theorem".

Informal statement (MacMahon 1916): for a complex (or commutative-ring) matrix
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
`constantCoeff φ = ↑u` (`Mathlib/RingTheory/MvPowerSeries/Inverse.lean`).  Here
`constantCoeff (det (1 - diag X * A.map C)) = det 1 = 1`, so `u = 1 : Rˣ` and the
right-hand side is the genuine power-series inverse.  The statement is total
over every `CommRing R` and every `n : ℕ` (including `n = 0`).

## 2. Hand sanity checks (done before locking `Challenge.lean`)

| case | LHS | RHS |
|---|---|---|
| `m = 0` | `1` | `constantCoeff (invOfUnit φ 1) = 1` |
| `n = 1`, `m = (m)` | `[xᵐ] (a x)ᵐ = aᵐ` | `[xᵐ] (1 - a x)⁻¹ = aᵐ` |
| `n = 2`, `m = (1,1)` | `[x₁x₂] (a₁₁x₁+a₁₂x₂)(a₂₁x₁+a₂₂x₂) = a₁₁a₂₂ + a₁₂a₂₁` | `[x₁x₂] ((1-a₁₁x₁)(1-a₂₂x₂) - a₁₂a₂₁x₁x₂)⁻¹ = a₁₁a₂₂ + a₁₂a₂₁` |
| `n = 2`, `m = (2,2)` | `a₁₁²a₂₂² + 4a₁₁a₂₂a₁₂a₂₁ + a₁₂²a₂₁²` | same (expanded geometric series) |

Sign check for `n = 2, m = (1,1)`: the inverse is
`1/((1-a₁₁x₁)(1-a₂₂x₂)) · 1/(1 - a₁₂a₂₁x₁x₂/((1-a₁₁x₁)(1-a₂₂x₂)))`; the `x₁x₂`
coefficient is `a₁₁a₂₂ + a₁₂a₂₁`, i.e. the `-a₁₂a₂₁x₁x₂` in the determinant
becomes `+a₁₂a₂₁` in the geometric expansion. ✓

## 3. Dedup / absence gate (2026-12-22)

| check | query | verdict |
|---|---|---|
| repos | `search/repositories?q=MacMahon+master+theorem+Lean` | `total=0` |
| mathlib code | `repo:leanprover-community/mathlib4 MacMahon` | 1 hit: `docs/1000.yaml` (the target list itself) |
| mathlib open PRs | `repo:leanprover-community/mathlib4 is:pr is:open MacMahon` | `total=0` |
| LTS proofs index | `macmahon` in `proofs/` tree of `lefttosolve2/open-math-agents` (70,602 paths) | 0 hits |

Note: GitHub-wide code search finds Lean repositories named `MacMahon`
(`LeanPool/lean-pool`, `carlostoledo1891/cert-machine`) but they formalize
*MacMahon cubes / coloured-cube classification*, an unrelated combinatorial
problem, not the Master Theorem.  No formalization of the Master Theorem was
found in any language.

## 4. Proof route

The proof is the **Good–Lagrange Form 2 specialization** (the standard route;
Wikipedia attributes it to I. J. Good 1960/1962, see also Cartier–Foata 1969).
It is algebraic: no complex analysis, no contour integrals, valid over an
arbitrary commutative ring.

### Good–Lagrange inversion (multivariate, Form 2)

Let `Φᵢ(u) ∈ K[[u]]` with `Φᵢ(0) ∈ Kˣ`, and let `u` be the unique solution of
`uᵢ = xᵢ Φᵢ(u)`.  Define `Jᵢⱼ = (uⱼ/Φᵢ) ∂Φᵢ/∂uⱼ`.  Then for all `m` and `H`:

```
[x^m] H(u(x)) / det(1 - J(u(x)))  =  [u^m] H(u) ∏ᵢ Φᵢ(u)^{mᵢ}.        (GL2)
```

### Specialization to MacMahon

Take `Φᵢ(u) = 1 + (A u)ᵢ = 1 + ∑ⱼ aᵢⱼ uⱼ` and `H = 1`.

1. **Top-degree extraction.** `∏ᵢ Φᵢ^{mᵢ}` has total degree at most `|m|`, and
   `u^m` has total degree exactly `|m|`; hence
   `[u^m] ∏ᵢ Φᵢ^{mᵢ} = [u^m] ∏ᵢ (A u)ᵢ^{mᵢ}` (every factor must contribute its
   degree-1 part).
2. **Jacobian.** `Jᵢⱼ = uⱼ aᵢⱼ/Φᵢ`.  Conjugating `1 - J` by `diag(u)` does not
   change the determinant: `det(1 - J) = det(1 - J̃)` with
   `J̃ᵢⱼ = uᵢ aᵢⱼ/Φᵢ`.
3. **Elimination.** On the system `uᵢ = xᵢ Φᵢ(u)` we have `uᵢ/Φᵢ(u) = xᵢ`, so
   `J̃(u(x))ᵢⱼ = xᵢ aᵢⱼ`, i.e. `J̃(u(x)) = X A` with `X = diag(x)`.  Therefore
   `det(1 - J(u(x))) = det(1 - X A)`.
4. Combining (GL2) with steps 1–3 gives the theorem.

### Equivalent residue form (what Lean actually has to check)

With `xᵢ(u) = uᵢ/Φᵢ(u)` (so `uᵢ/xᵢ(u) = Φᵢ(u)`), the change-of-variables formula
for coefficient extraction is

```
[x^m] F(x) = [u^m] F(x(u)) · det(∂x/∂u) · ∏ᵢ (uᵢ/xᵢ(u))^{mᵢ+1}.        (CV)
```

For `F(x) = 1/det(1 - X A)` and `xᵢ(u) = uᵢ/Φᵢ(u)` one computes

```
∂xᵢ/∂uⱼ = (1/Φᵢ) (δᵢⱼ - uᵢ aᵢⱼ/Φᵢ),
det(∂x/∂u) = det(1 - J̃) / ∏ᵢ Φᵢ,
F(x(u)) = 1/det(1 - J̃),
```

so `(CV)` reduces exactly to the theorem.  `(CV)` is the multivariate formal
residue change-of-variables law.

## 5. Lemma DAG

| ID | Name | Target | Depends on | Status |
|---|---|---|---|---|
| M00 | `macmahon_setup` | definitions `Xvec`, `Phi A u i = 1 + ∑ⱼ C aᵢⱼ Xⱼ` | — | TODO |
| M01 | `constantCoeff_det_one_sub` | `constantCoeff (det (1 - diag X * A.map C)) = 1` | M00 | TODO |
| M02 | `det_one_sub_eq_sum` | principal-minor expansion `det(1 - diag X A) = ∑_{S} (-1)^|S| det(A_S) x^S` | M00 | TODO |
| M03 | `coeff_top_extract` | `[u^m] ∏ (1+Qᵢ)^{mᵢ} = [u^m] ∏ Qᵢ^{mᵢ}` when `order Qᵢ ≥ 1` | M00 | TODO |
| M04 | `coeff_change_of_vars` | `(CV)` for `x(u)` with `x(0)=0`, invertible linear part | M00 | **BLOCKED** (needs multivariate residue change of variables; not in Mathlib) |
| M05 | `jacobian_det` | `det(∂x/∂u) = det(1 - J̃)/∏ Φᵢ` for `x = u/Φ` | M00 | TODO |
| M06 | `det_conj_diag` | `det(1 - J) = det(1 - J̃)` | M00 | TODO |
| M07 | `macmahon_master` | main statement | M01–M06 | TODO |

## 6. Mathlib inventory at the pin (checked 2026-12-22 via Loogle)

- `MvPowerSeries.subst` and a full substitution API exist:
  `Mathlib/RingTheory/MvPowerSeries/Substitution.lean` (`HasSubst`,
  `coeff_subst`, `subst_mul`, `subst_comp_subst`, …).
- `MvPowerSeries.invOfUnit` and `coeff_invOfUnit` exist:
  `Mathlib/RingTheory/MvPowerSeries/Inverse.lean`.
- `MvPowerSeries.derivative` exists: `Mathlib/RingTheory/MvPowerSeries/Derivative.lean`.
- **Missing:** the multivariate formal residue change-of-variables law `(CV)`
  and a formal implicit-function theorem for `MvPowerSeries`.  These are the
  true blockers for `M04`; `MvPowerSeries.subst` gives a starting point but
  `(CV)` is a substantial development of its own.

## 7. Risks and fallbacks

| risk | mitigation |
|---|---|
| `(CV)` is a large missing piece | prove the special case `x = u/Φ` directly, or reduce `(CV)` to the univariate substitution law one variable at a time |
| implicit solution `u(x)` not available | the residue form `(CV)` never needs `u(x)`: only the explicit `x(u)`, which is `MvPowerSeries.subst` of `uᵢ · invOfUnit Φᵢ` |
| `invOfUnit` API friction | use `Ring.inverse` on the power series, or bundle the unit explicitly |
| time budget | M01–M03 and the exact statement are independently valuable; the theorem stays `sorry` until every node is closed |
