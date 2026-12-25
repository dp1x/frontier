# Muirhead's inequality (`Q?`, 1903) — full IFF and equality case

Flagship Lean project for Muirhead's inequality in its sharp form: for every
`n : ℕ` and every `q p : Fin n → ℝ`,

```lean
theorem muirhead_full {n : ℕ} (q p : Fin n → ℝ) :
    ((∀ z : Fin n → ℝ, (∀ i, 0 < z i) → symmMean z q ≤ symmMean z p) ↔ Majorizes q p) ∧
    (Majorizes q p → ∀ z : Fin n → ℝ, (∀ i, 0 < z i) →
      (symmMean z q = symmMean z p ↔ PermEq q p ∨ ∀ i j, z i = z j))
```

The statement allows real exponents of either sign and strictly positive
variables. `Majorizes q p` is the decreasing-rearrangement prefix-sum
majorization with equal total sums; `PermEq q p` means `q = p ∘ σ` for a
permutation `σ`.

## Proof architecture

All Solution modules are below 300 lines:

- `Solution/Muirhead/Majorize.lean` (253 lines): the locked definitions
  replicated in the solution module, stable sorting (`Tuple.sortDesc`),
  uniqueness of antitone rearrangements, permutation invariance of
  `symmMean`, constant-vector evaluation, and permutation bookkeeping.
- `Solution/Muirhead/TTransform.lean` (187 lines): the `tTransform` update,
  exact pair factorization
  `(x^a y^b + x^b y^a) - (x^a' y^b' + x^b' y^a')
   = (xy)^b (u^(1-t) - v^(1-t))(u^t - v^t)`
  with `u = x^(a-b)`, `v = y^(a-b)`, and the strict/nonstrict two-variable
  endpoint inequalities.
- `Solution/Muirhead/TermPair.lean` (246 lines): pairing permutation terms
  under `σ ↦ σ * Equiv.swap j k`, the one-step nonstrict and strict
  T-transform inequalities for `symmMean`.
- `Solution/Muirhead/DescentBase.lean` (98 lines): maximum-sum-over-K-subsets
  for antitone data via `Finset.orderEmbOfFin`, and permutation-cardinality
  helpers.
- `Solution/Muirhead/DescentSetup.lean` (176 lines): construction of the
  descent pair `j < k`, step size `ε = min (p j - q j) (q k - p k)`, and
  `t = ε / (p j - p k)`, with `0 < t < 1` and the support properties.
- `Solution/Muirhead/Descent.lean` (299 lines): proves that `p' = tTrans p j k t`
  is antitone, still majorized by `q`, has equal total sum, and strictly
  decreases the number of differing coordinates.
- `Solution/Muirhead/Necessity.lean` (216 lines): constant-vector tests
  (`z = 2` and `z = 1/2`) give sum equality; step-vector tests
  `t^(prefix q K) ≤ symmMean z q ≤ symmMean z p ≤ n! * t^(prefix p K)`
  with `t = (n! + 1)^(1/(M_q - M_p))` contradict a strict prefix excess.
- `Solution/Muirhead/Main.lean` (136 lines): strong induction on
  `diffCount q p` proves sorted sufficiency; descent with a nonconstant
  `z` gives the equality characterization (`q = p` or `z` constant).
- `Solution.lean`: root wrapper matching the locked `Challenge.lean` name.

No lemma in `Solution/` uses `sorry`, `admit`, `axiom`, `native_decide`,
`unsafe`, `partial`, `implemented_by`, `extern`, or `decide := true`.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/51785335182> certifies
commit `81c7f7c2f79410b51a70e07f9fd7fbca93e5ad03` on `feat/math-firehose`:

- `lake build` successful (18267 jobs);
- `lake comparator --config comparator.json --paranoid` exit 0;
- all six kernels accept: Lean paranoid, `lean4lean` (17,352 declarations),
  `nanoda`, `con-leche` (17,351 declarations, `--verified`), `con-ron`
  (17,351 declarations, `--verified`), and Lean default;
- exported constants contain only the permitted axioms `propext`,
  `Classical.choice`, `Quot.sound`; no `sorry` or introduced axiom in the
  Solution;
- 19 warning lines: 18 module-system notices for the umbrella `Mathlib`
  imports (two each across `Challenge.lean` and the eight Solution modules)
  and the intentional `Challenge.lean` sorry; zero proof-logic warnings.

## Reproducing

Local Lean/Lake compilation is intentionally not run in this workspace.
Trigger CI with:

```bash
gh workflow run flagship-muirhead.yml --ref feat/math-firehose -f expect=accept
```

## Step 0 live absence findings (2026-12-25)

- `mathlib4` code search `Muirhead`: 0 hits; no `docs/1000.yaml` entry.
- `mathlib4` open PRs `Muirhead`: 0; issues: 0.
- LTS `lefttosolve2/open-math-agents` `proofs/` tree: 0 `muirhead` hits
  (60,410 proof paths; tree truncated at 100k entries).
- `peakpoint/muirhead` is Lean 3 only (`leanpkg.toml` toolchain
  `leanprover-community/lean:3.50.2`).
- External Lean 4 proofs were found and are disclosed in
  `MATHLIB_PR_FACTS.md`: TauCeti proves the inequality and its inequality
  converse for real exponents but not the equality characterization;
  LeanPool proves a natural-exponent sum-of-squares inequality. Neither is
  in Mathlib, has a Mathlib PR, or matches the full locked statement here.

## References

- R. F. Muirhead, *Some methods applicable to identities and inequalities of
  symmetric algebraic functions of n letters*, Proc. Edinburgh Math. Soc.
  21 (1903), 144–157.
- G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, Theorem 45.
- A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of
  Majorization and Its Applications*, 4.B.5.
