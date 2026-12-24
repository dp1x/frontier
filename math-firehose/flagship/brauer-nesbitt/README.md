# Brauer–Nesbitt theorem (`Q4958227`)

Flagship Lean project for the characteristic-polynomial form of the
Brauer–Nesbitt theorem. The proof is CI-certified on branch
`feat/math-firehose`.

## Statement

For a field `k`, a finite-dimensional `k`-algebra `A`, and finite-dimensional
`A`-modules `M` and `N` with compatible `k`-structures, equality of the
characteristic polynomial of every `a : A` implies that `M` and `N` have
composition series of equal length whose factors are pairwise `A`-isomorphic
after a permutation. The statement is valid in every characteristic and does
not assume that `k` is algebraically closed.

The locked declaration is in `Challenge.lean`. `bnFactor` is the successive
quotient of a `CompositionSeries (Submodule A M)`, and the action is
`Algebra.lsmul`.

## Proof architecture

- `Basic.lean`: challenge-compatible `bnFactor` and finite-dimensional quotient
  instances.
- `Filtration.lean`: characteristic-polynomial multiplicativity through short
  exact sequences and composition series.
- `IdempotentLift.lean`: characteristic-free lifting of idempotents modulo a
  nilpotent ideal.
- `Semisimple.lean`: Jacobson-radical quotient, Artin–Wedderburn block data,
  block actions on simple modules, and same-block equivalences.
- `Main.lean`: root-multiplicity calculation for lifted block idempotents,
  blockwise multiplicity matching, and the final permutation.
- `Solution.lean`: root-namespace wrapper matching the locked challenge name.

## CI certification

Run <https://github.com/dp1x/frontier/actions/runs/51642879522> certifies
commit `ec31363` with:

- `lake build` successful;
- `lake comparator --config comparator.json --paranoid` successful;
- all six kernels accepting: Lean paranoid, `lean4lean`, `nanoda`,
  `con-leche`, `con-ron`, and Lean default;
- exported axioms exactly `{propext, Classical.choice, Quot.sound}`;
- no `sorry` or banned escape hatch in `Solution/`.

The comparator checked 28,190 declarations with `lean4lean` and 28,189 with
each of `con-leche` and `con-ron`. The 34 warning lines in the combined log are
module-system notices, the intentional `sorry` in `Challenge.lean`, and
cosmetic/deprecation/style lints; the accepted `Solution/` proof introduces no
axioms.

## Reproducing

Local Lake compilation is intentionally not run in this workspace. Use CI:

```bash
gh workflow run flagship-brauer-nesbitt.yml --ref feat/math-firehose -f expect=accept
```

The workflow resolves dependencies, downloads the Mathlib cache, builds the
project, and runs the paranoid comparator. It uploads both build and comparator
logs.
