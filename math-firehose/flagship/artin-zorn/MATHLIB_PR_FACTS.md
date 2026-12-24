# Mathlib upstream facts — Artin–Zorn (`Q2558669`)

**Facts only. This is not PR text.** A human must write any Mathlib PR,
review, or Zulip prose and make any attribution or placement decision.

Collected 2026-12-24 via `gh api` / `curl` (no web search tool).

## Target and absence

- `Q2558669` in `leanprover-community/mathlib4` `docs/1000.yaml` has the title
  `Artin–Zorn theorem` only; it has no `decl`, `decls`, or `url` field.
- `Mathlib/RingTheory/LittleWedderburn.lean` still contains the TODO note:
  "When alternativity is added to Mathlib, one could formalise the Artin-Zorn
  theorem, which states that any finite alternative division ring is in fact a
  field."
- Mathlib code search for `IsAlternative`: 0 hits (Mathlib has no
  alternative-ring API at this pin).
- Mathlib PR search `Artin Zorn in:title type:pr`: 0 open PRs.

## Formal declaration

The locked statement is in `Challenge.lean`:

```lean
theorem artin_zorn
    {A : Type*} [NonAssocRing A] [Finite A] [Nontrivial A] [NoZeroDivisors A]
    (hLeftAlt : ∀ x y : A, x * (x * y) = (x * x) * y)
    (hRightAlt : ∀ x y : A, (x * y) * y = x * (y * y)) :
    (∀ x y z : A, (x * y) * z = x * (y * z)) ∧ (∀ x y : A, x * y = y * x)
```

Relevant API facts used by the proof at this pin:

- `associator` and `associator_cocycle` are in
  `Mathlib/Algebra/Ring/Associator.lean`; the proof adds local additivity and
  alternativity lemmas for `associator`.
- `littleWedderburn` (priority 100 instance): `(D : Type*) [DivisionRing D]
  [Finite D] : Field D`, module `Mathlib.RingTheory.LittleWedderburn`; alias
  `Finite.divisionRing_to_field`.
- `Finite.isDomain_to_isField (D) [Finite D] [Ring D] [IsDomain D] : IsField D`
  is in `Mathlib.RingTheory.LittleWedderburn`.
- `NoZeroDivisors.to_isDomain` converts a finite associative `NonAssocRing`
  with no zero divisors to `IsDomain` after installing the associativity
  instance.
- `IsCyclic.exists_monoid_generator` supplies a generator of the finite cyclic
  unit group `Aˣ` of a finite field.
- `NonAssocRing` is defined in `Mathlib/Algebra/Ring/Defs.lean`; it provides
  `MulZeroClass`, so `[NoZeroDivisors A]` typechecks.

## Prior art observed on GitHub (2026-12-24)

- `LeanPool/lean-pool` contains
  `LeanPool/CompositionAlgebrasOverRings/Nonassociative/Alternative/`
  (`Defs.lean`, `Moufang.lean`, `Artin.lean`), Apache-2.0, targeting Mathlib
  v4.36.0. The solution here adapts that associator/Moufang and Schafer
  word-induction proof and adds the unital-closure wrapper needed for the
  Artin–Zorn argument.
- `TauCetiProject/TauCeti` contains
  `TauCeti/Algebra/Ring/Alternative/Artin.lean`, Apache-2.0, including an
  Artin–Zorn theorem for Mathlib `master` at a newer toolchain; the finite
  analytic promotion and Zorn argument here follow the same standard strategy.
- Neither is a Mathlib upstream declaration; both were used only as public
  proof references.

## CI facts

- The proof source was certified at commit `3eaacc2` by
  <https://github.com/dp1x/frontier/actions/runs/51666987406>.
- `lake build` succeeded (18,257 jobs).
- The paranoid comparator accepted the solution on Lean paranoid,
  `lean4lean`, `nanoda`, `con-leche`, `con-ron`, and Lean default.
- The comparator export listed exactly `propext`, `Classical.choice`, and
  `Quot.sound` as axioms.
- `lean4lean` checked 28,768 declarations; `con-leche` and `con-ron` each
  accepted 28,767 declarations (`--verified`).
- The combined log has 14 warning lines: module-system notices, the intentional
  `Challenge.lean` sorry, style `letI` lints, unused section-variable warnings,
  and one class-reducibility warning; no `Solution/` sorry or introduced axiom.
- The certification was CI-only; no local Lake build is evidence for this
  record.
