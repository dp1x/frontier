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
| `Solution.lean` / `Solution/MacMahon/Main.lean` | **`sorry` stub** for the final assembly |
| `Solution/MacMahon/DetAux.lean` | **M01 proved**: `constantCoeff (det (1 - diag X * A.map C)) = 1` and `constantCoeff (invOfUnit ... 1) = 1` |
| `Solution/MacMahon/Words.lean` | **W1–W3 proved**: multinomial expansion over dart families, content, `∏ X = ∏ X j ^ content j`, and the coefficient formula `coeff m (∏ᵢ (∑ⱼ C (A i j) X j)^{mᵢ}) = ∑_W [content W = m] ∏ A` |
| `Solution/MacMahon/DetExpand.lean` | **D1–D2 proved**: principal-minor expansion `det (1 - B) = ∑_S (-1)^{|S|} det (B_S)` and its specialization `det (1 - diag X · A.map C)` |
| Full proof | **not done**; Phase 22 switched to the elementary cycle-toggling involution, see `PROOF_PLAN.md` §4 |
| WIP | `wip/Master.lean` holds the in-progress cycle/sign machinery (not part of the build) |

## Proof route

Phase 22 replaced the Good–Lagrange/residue route by an elementary
**functional-graph cycle-toggling involution** (no residues, no derivatives, no
`Field`/`CharZero` assumptions), written out in full in `PROOF_PLAN.md` §4:
expanding `det (1 - X A)` over principal minors and the right-hand side over
dart families turns the claim into a signed sum over `(S, σ, W)`; appending the
σ-letters to the words exhibits it as a sum over full word families `V` of
`∏ A · ∑_{S union of τ_V-cycles} (-1)^{|S|} sign (τ_V|_S)`, and toggling `S` by a
single cycle `C` of `τ_V` cancels every term.  See `PROOF_PLAN.md` §4 for the
details and §4.5 for the Lean node status.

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
