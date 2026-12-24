# Mathlib upstream facts — Brauer–Nesbitt (`Q4958227`)

**Facts only. This is not PR text.** A human must write any Mathlib PR,
review, or Zulip prose and make any attribution or placement decision.

Collected 2026-12-24 from the pinned Mathlib v4.36.0 tree and the recorded
`gh api` / loogle searches.

## Target and absence

- `Q4958227` in `mathlib4/docs/1000.yaml` has the title
  `Brauer–Nesbitt theorem` only; it has no `decl`, `decls`, or `url` field.
- The recorded Mathlib PR search `Brauer Nesbitt type:pr` returned zero open
  PRs.

## Formal declaration

The locked statement is in `Challenge.lean`:

```lean
theorem brauer_nesbitt_charpoly
    {k : Type*} [Field k]
    {A : Type*} [Ring A] [Algebra k A] [FiniteDimensional k A]
    {M N : Type*} [AddCommGroup M] [Module A M] [Module k M]
    [IsScalarTower k A M] [FiniteDimensional k M]
    [AddCommGroup N] [Module A N] [Module k N]
    [IsScalarTower k A N] [FiniteDimensional k N]
    (hChar : ∀ a : A,
      (Algebra.lsmul k k M a).charpoly =
        (Algebra.lsmul k k N a).charpoly) :
    ∃ (cM : CompositionSeries (Submodule A M))
      (cN : CompositionSeries (Submodule A N))
      (hLen : cM.length = cN.length) (σ : Equiv.Perm (Fin cM.length)),
      ∀ i : Fin cM.length,
        Nonempty (bnFactor cM i ≃ₗ[A] bnFactor cN (hLen ▸ σ i))
```

Relevant API facts used by the proof:

- `CompositionSeries` is a `RelSeries` over a lattice with
  `JordanHolderLattice`; `CompositionSeries.Equivalent`, `.length_eq`, and
  `jordan_holder` are available.
- The series accessor is `s.toFun : Fin (s.length + 1) → X`.
- `Algebra.lsmul k k M : A →ₐ[k] (M →ₗ[k] M)` supplies the characteristic
  polynomial of the algebra action.
- `IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing` supplies the
  Artin–Wedderburn product-of-matrix-algebras decomposition used by the
  solution.

## CI facts

- The proof source was certified at commit `ec31363` by
  <https://github.com/dp1x/frontier/actions/runs/51642879522>.
- The paranoid comparator accepted the solution on Lean paranoid,
  `lean4lean`, `nanoda`, `con-leche`, `con-ron`, and Lean default.
- The comparator export listed exactly `propext`, `Classical.choice`, and
  `Quot.sound` as axioms.
- The certification was CI-only; no local Lake build is evidence for this
  record.
