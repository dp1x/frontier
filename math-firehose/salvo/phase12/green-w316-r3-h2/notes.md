# Prover notes: `OMA.R_Green14_W_3_16_R3.H2`

Target file: `math-firehose/salvo/phase12/sources/Green14.W_3_16.R3.lean`
(vendored at `math-firehose/lean/oma/reductions/Green14.W_3_16.R3.lean`).
Decl to prove: `OMA.R_Green14_W_3_16_R3.H2`, a `def ... : Prop`.

Verdict: **stopped / partial**. The target is the finite upper bound
`W(3,16) ≤ 238` (a computer-verified value), not a hand-provable step. Only the
easy case is proved in `attempt.lean`; the remaining goal is recorded below.

## Back-translation

Let `W(k, r)` be the least `N` such that every red/blue colouring of
`{1, ..., N}` contains a red `k`-term arithmetic progression or a blue `r`-term
progression (this is `Green14.W`, `Green14.mixedMonoAPGuaranteeSet` in the
pinned `FormalConjectures.GreensOpenProblems.14`).  The known value is

  `W(3, 16) = 238`   (`Green14.W_3_16`, attributed there to Ahmed-Kullmann-Snevily [AKS14]).

`H2` says, in plain terms:

> For every colouring `c : {1,...,238} → {0,1}`, if no shift `p ∈ {1,...,79}`
> is a period of `c` (i.e. `c(y) = c(x)` whenever `y = x + p` and both lie in
> `{1,...,238}`), then `c` has a monochromatic 0-coloured 3-term progression or
> a monochromatic 1-coloured 16-term progression.

Since `H2` is a `def ... : Prop`, the step target is the constant
`OMA.R_Green14_W_3_16_R3.H2` itself; a literal
`type_of% @OMA.R_Green14_W_3_16_R3.H2` elaborates to `Prop` and is not the
intended statement.

In the reduction file, `main : H1 → H2 → H3 → (W(3,16) = 238)` combines:

* `H1` -- the same conclusion under the opposite hypothesis, that some
  `p ∈ {1,...,79}` *is* a period. This is **already proved** in the file
  (`periodic_case`, using `progression_finset`; the key point is that the least
  red point is `≤ p`, so `x, x+p, x+2p` stay inside the interval because
  `3·79 + 1 = 238`);
* `H2` -- the aperiodic case, this target;
* `H3` -- the lower witness, an avoiding colouring of `{1,...,237}`.

## Why `H2` is essentially the whole finite value

Given `H1`, `H2` is *equivalent* to `238 ∈ Green14.mixedMonoAPGuaranteeSet 3 16`:

* membership implies `H2` directly (`green14_w316_solution_of_guarantee`);
* `H2` plus `periodic_case : H1` gives membership
  (`green14_w316_guarantee_of_solution`).

Moreover the aperiodicity hypothesis is generic, so it prunes almost nothing:
for a fixed `p`, being `p`-periodic forces `238 - p` independent equalities, which
a random colouring satisfies with probability `2^-(238-p) ≤ 2^-159`; over the 79
shifts the union bound is below `2^-152`.  So `H2` is not a weaker statement than
the full upper bound -- it covers essentially every colouring.

`W(3,16) = 238` is a known computed value from the literature; the pinned
`FormalConjectures` file states it as a theorem with an unfilled proof.  The
upper bound is a finite computer search; the neighbouring value `W(3,20)` is
described in the same file as established by FPGA-based SAT solving [Ko15].
There is no known short human proof: the same pinned file records that even the
growth of `W(3,r)` is a research question (e.g. `green_14_quadratic`: `W(3,r)`
is not `O(r^2)`), so exact values are computational data rather than instances
of a formula.

## Stage 1 -- automation sweep

Local Lean is disabled on this host (Windows ARM64), so **no tactic was actually
run**; this is a static assessment.

| tactic | why it cannot close the goal |
|---|---|
| `grind`, `aesop` | goal is `∀ c : Icc 1 238 → Fin 2, ...` with existential AP conditions; no local structure, the case space is `2^238` |
| `omega` | only Presburger arithmetic; the goal has functions into `Fin 2` and `Finset`/`IsAPOfLength` |
| `simp`, `simp_all`, `norm_num` | nothing rewrites `H2` to a decidable normal form |
| `linarith`, `nlinarith`, `ring`, `positivity`, `tauto`, `field_simp`, `grobner` | no arithmetic/algebraic/tautological structure |

`decide` (kernel): usable only for a *single explicit witness* -- that is the
pattern used for lower bounds in this repo (e.g. `decide +kernel` on a 278-bit
pattern in `Green14.W_3_17.R2`).  The upper bound quantifies over `2^238`
colourings, which kernel reduction cannot do.

## Stage 2 -- what a manual proof would need

An avoiding colouring is exactly a colouring whose red set is 3-AP-free and
whose blue set is 16-AP-free.  Elementary consequences: red is 3-AP-free; every
window of 16 consecutive positions contains a red point (otherwise a blue
16-AP with difference 1); the midpoint of two same-parity red points is blue.

A density split ("red is 3-AP-free, hence small; blue is then dense, hence
contains a 16-AP") does not close with elementary bounds: the difference-1
constraint alone already permits 224 blue points, while 3-AP-free red sets with
far more than 14 points exist, so `|red| + |blue| = 238` is not contradicted by
crude estimates.  The threshold is exactly 238, so any proof would have to be
sharp -- in practice an exhaustive case analysis.

That is exactly what this repo does for comparable upper bounds: e.g.
`Green14.W_3_19.R3.lean` is a 500 KB hand-written case analysis whose header
records 62,473 binary splits, forced choices and empty rows.  Producing and
debugging such a proof needs a working local Lean or many CI rounds; neither is
available in this session.

## Scratch experiments (not evidence, not part of the Lean submission)

Rust scratch programs under `R:\firehose\scratch\w316` (deleted after the
session) were used to probe the search space:

* plain DFS (red first) on length 237: 1.2e9 nodes, no witness found;
* 200 randomised restarts with a 300k-node budget each: no witness found;
* a simple DPLL with unit propagation over the AP clauses decides small
  lengths quickly (e.g. `n = 199`: 251k nodes, 55 s) but is far too slow at
  237/238 within the time budget.

I did **not** independently confirm the threshold 238 by search; the ground
truth used here is the published value `W(3,16) = 238`.

## What `attempt.lean` contains

* `green14_w316_blue_progression_of_no_red` -- fully proved: if no point is
  red, then `1, ..., 16` is a blue 16-term progression (via the imported
  `progression_finset`).
* `green14_w316_solution_of_guarantee` and
  `green14_w316_guarantee_of_solution` -- fully proved equivalence described
  above.
* `solution : R_Green14_W_3_16_R3.H2` -- the no-red branch is proved; the
  branch with a red point is left as a single placeholder goal.

No banned token is used; the file simply does not close the last goal.

## Confidence

* Truth of `H2`: **high** -- it follows from the published `W(3,16) = 238`
  together with `H1` (proved in the imported file) and the reduction `main`.
* Completeness of a proof in this session: **very low** -- the remaining goal is
  the computed upper bound, which has no known hand proof.

## Remaining goal

After

```lean
intro c hper
by_cases hred : ∃ x : Icc (1 : ℕ) 238, c x = 0
· exact green14_w316_solution_of_guarantee ?_ c hper
```

the only goal left is

```lean
238 ∈ Green14.mixedMonoAPGuaranteeSet 3 16
```

i.e. `∀ c : Icc 1 238 → Fin 2`, red 3-AP or blue 16-AP -- the finite upper bound
`W(3,16) ≤ 238`.  Closing it needs a certified exhaustive search (e.g. a
verified SAT certificate or the case-analysis style of
`Green14.W_3_19.R3.lean`), which is beyond this session.
