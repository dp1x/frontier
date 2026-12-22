# MacMahon's Master Theorem

Flagship Lean project for target **Q6722024** (MacMahon's Master Theorem,
1916), staged inside `dp1x/frontier` on branch `feat/math-firehose`.
No standalone GitHub repository is created.

## Statement (as locked in `Challenge.lean`)

For every commutative ring `R`, every `n : ℕ`, every `A : Matrix (Fin n) (Fin n) R`
and every multi-index `m : Fin n →₀ ℕ`:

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

Read: `[x^m] (det (1 - diag x · A))⁻¹ = [x^m] ∏ᵢ (∑ⱼ aᵢⱼ xⱼ)^{mᵢ}` in
`MvPowerSeries (Fin n) R`.  `invOfUnit` is Mathlib's power-series inverse; the
determinant has constant coefficient `1`, so the inverse is genuine.

Hand checks before locking the statement: `m = 0` (both `1`), `n = 1`
(`aᵐ = aᵐ`), `n = 2, m = (1,1)` (`a₁₁a₂₂ + a₁₂a₂₁`, sign checked), and
`n = 2, m = (2,2)` (`a₁₁²a₂₂² + 4a₁₁a₂₂a₁₂a₂₁ + a₁₂²a₂₁²`).  Details in
`PROOF_PLAN.md`.

## Pin

- `lean-toolchain`: `leanprover/lean4:v4.36.0`
  (Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- Mathlib `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

## Status

| Item | State |
|---|---|
| `Challenge.lean` | compiles in CI; audited statement |
| `Solution.lean` / `Solution/MacMahon/Main.lean` | **`sorry` stub** (smoke stage) |
| `Solution/MacMahon/DetAux.lean` | **M01 proved**: `constantCoeff (det (1 - diag X * A.map C)) = 1` and `constantCoeff (invOfUnit ... 1) = 1` (run 51055830095, green) |
| Smoke CI run | <https://github.com/dp1x/frontier/actions/runs/51053837053> (success) |
| Comparator on stub | correctly **rejects**: `error: Illegal axiom detected: 'sorryAx'` |
| Full proof | **not done**; see `PROOF_PLAN.md` for the DAG and blocker |

## Proof route (planned)

Good–Lagrange Form 2 with `Φᵢ(u) = 1 + (A u)ᵢ` specializes to the theorem:
the top-degree part of `∏ Φᵢ^{mᵢ}` is `∏ (A u)ᵢ^{mᵢ}`, and on
`uᵢ = xᵢ Φᵢ(u)` the conjugated Jacobian is exactly `X A`, so
`det(1 - J(u(x))) = det(1 - X A)`.  The missing Lean ingredient is the
multivariate formal residue change-of-variables law; `MvPowerSeries.subst` and
`MvPowerSeries.invOfUnit` exist in Mathlib v4.36.0 but the change-of-variables
law does not.  See `PROOF_PLAN.md` §5–§6.

## Reproducing

Local `lake build` is prohibited in this workspace.  CI:

```bash
gh workflow run flagship-macmahon.yml --ref feat/math-firehose -f expect=reject-sorry
```

(`expect=accept` once the proof is complete.)  The workflow runs
`lake update`, `lake exe cache get`, `lake build` and
`lake comparator --config comparator.json --paranoid` on `ubuntu-latest` and
uploads both logs as artifacts.

Static banned-token pre-filter (no Lean needed):

```bash
python math-firehose/lint.py $(find math-firehose/flagship/macmahon-master/Solution -name '*.lean')
```
