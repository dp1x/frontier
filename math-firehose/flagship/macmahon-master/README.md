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

## Proof outline

Elementary *functional-graph cycle toggling*: no residues, no derivatives, no
`Field`/`CharZero` assumptions.  Write `X = diag x`, `D = det (1 - X · A.map C)`,
and let `G := macmahonSeries A` be the series whose `m`-th coefficient is the
right-hand side.  It suffices to show `D * G = 1`, since then `G` is the
power-series inverse of `D`.

1. **Principal minors** (`DetExpand.lean`):
   `D = ∑_S (-1)^|S| det(A_S) x^S`, where `A_S` is the submatrix on `S`.
2. **Words** (`Words.lean`): the `m`-th coefficient of
   `∏ᵢ (∑ⱼ Aᵢⱼ xⱼ)^{mᵢ}` is `∑_W ∏ A(i, W i d)` over dart families `W` with
   `content W = m`.
3. **Coefficient of `D * G`**: expanding `D` and taking the `m`-th coefficient
   reduces to `∑_{S ⊆ supp m} (-1)^|S| det(A_S) · [x^{m-1_S}] G`, a signed sum
   over `(S, σ, W)` with `σ ∈ Perm S` and `content W = m - 1_S`.
4. **Reindexing** (`Master.lean`, `sum_perm_words`): appending the `σ`-letters
   to the words gives a family `V` with `content V = m`; then `S` is exactly a
   union of cycles of the last-letter map `τ_V`, and `(S, σ, W) ↦ (V, S)` is a
   bijection.
5. **Cancellation** (`Toggle.lean`, `sum_neg_one_pow_sgnR_eq_zero`): for
   `m ≠ 0` the inner sum over unions of cycles of `τ_V` vanishes: toggling
   `S ↦ S ∆ C` by one cycle `C` of `τ_V` is an involution that flips the sign of
   `(-1)^|S| sign(τ_V|_S)` (a cycle has `(-1)^|C| sign = -1`).
6. **Assembly** (`Assembly.lean`, `Main.lean`): the constant coefficient is
   `1`, so `D * G = 1` and `G = invOfUnit D 1`; the challenge statement is this
   identity read at `m`.

## File / line summary (Lean sources)

| File | Lines | Content |
|---|---:|---|
| `Challenge.lean` | 19 | target statement (the only `sorry`) |
| `Solution.lean` | 1 | imports `Solution.MacMahon.Main` |
| `Solution/MacMahon/Basic.lean` | 1 | umbrella `import Mathlib` |
| `Solution/MacMahon/DetAux.lean` | 43 | M01: constant coefficient of the determinant is `1` |
| `Solution/MacMahon/Words.lean` | 155 | W1–W3: multinomial expansion, content, coefficient formula |
| `Solution/MacMahon/DetExpand.lean` | 148 | D1–D2: principal-minor expansion of `det (1 - B)` |
| `Solution/MacMahon/Cycle.lean` | 373 | M1–M3: orbits/periods, `permOf`/`F`, cycle sign, symmetric difference |
| `Solution/MacMahon/Master.lean` | 532 | M5: words, last-letter map `tau`, reindexing `sum_perm_words` |
| `Solution/MacMahon/Toggle.lean` | 319 | M4: the cycle toggle and the inner cancellation |
| `Solution/MacMahon/Assembly.lean` | 290 | M6: coefficient comparison and inverse identification |
| `Solution/MacMahon/Main.lean` | 25 | the root-namespace theorem |

`Solution/` has 9 files and 1886 lines; 0 `sorry` and 0 banned tokens
(`math-firehose/lint.py`: `0 violation(s) in 9 file(s) checked`).

## Pin

- `lean-toolchain`: `leanprover/lean4:v4.36.0`
  (Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- Mathlib `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

## CI / comparator verdict

- Run: <https://github.com/dp1x/frontier/actions/runs/51302153073>
  (`flagship-macmahon`, commit `27fb44a`, branch `feat/math-firehose`, success).
- `lake comparator --config comparator.json --paranoid` → exit 0,
  **all six kernels accept**: Lean paranoid, `lean4lean` (14629 declarations),
  `nanoda`, `con-leche` (14628 declarations), `con-ron` (14628 declarations),
  Lean default.  Verbatim tail: `Your solution is okay!`
- Axioms of `macmahon_master`: `⊆ {propext, Classical.choice, Quot.sound}`
  (comparator export list; no `sorryAx`).
- Build warnings: 8, all cosmetic or structural:
  4 × module-system notice for the umbrella `import Mathlib`
  (`Challenge.lean` and `Solution/MacMahon/Basic.lean`, each built twice),
  1 × the intentional `declaration uses sorry` in `Challenge.lean`, and
  3 × unused-section-variable lints in `Cycle.lean`.

## Reproducing

Local `lake build` is prohibited in this workspace (heavy build trees must not
persist locally).  Run the CI job instead:

```bash
gh workflow run flagship-macmahon.yml --ref feat/math-firehose -f expect=accept
```

The workflow runs `lake update`, `lake exe cache get`, `lake build` and
`lake comparator --config comparator.json --paranoid` on `ubuntu-latest`, and
uploads both logs as artifacts.

Static banned-token pre-filter (no Lean needed):

```bash
python math-firehose/lint.py $(find math-firehose/flagship/macmahon-master/Solution -name '*.lean')
```
