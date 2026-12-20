# Reduction `Green14.W_3_20.R2.H2` -> `H1`, `H2` (position split)

Target: `OMA.R_Green14_W_3_20_R2.H2`, i.e. for every `c : Icc 1 389 -> Fin 2`,
if some 19-term progression `s` of colour-1 points inside `{1, ..., 349}` exists,
then there is a colour-0 3-term progression or a colour-1 20-term progression.

## The split

Both hypotheses keep the whole step (19-AP witness, range bound, colouring) and
differ only in a positional property of the witness `s`:

* `H1`: `s` is contained in a 20-term progression `t` with `t <= {1, ..., 349}`.
* `H2`: no such `t` exists.

`main` is the case distinction on that property; no other content is used.

## Why this is a real boundary

Write the witness as `s = {a, a+d, ..., a+18d}` (`d > 0`, `a >= 1`). Then

* `a + 18d <= 349`, hence `d <= 19` and `a + 19d <= 349 + d <= 368 <= 389`;
* any 20-term progression containing `s` is `s` plus one endpoint
  (`s` has 19 of its 20 points and a 19-subset of a 20-AP that is itself an AP
  must omit an endpoint, so the difference is the same `d`).

Hence the completion `t` inside `{1, ..., 349}` exists iff
`a + 19d <= 349` (right continuation) or `a >= d + 1` (left continuation).
The complementary case is therefore

`349 < a + 19d`, `a <= d`, `a + 18d <= 349`,

which forces `d >= 18` and gives exactly:

* `d = 18`, `8 <= a <= 18` (11 positions),
* `d = 19`, `1 <= a <= 7` (7 positions),

18 witness positions in total. So `H2` is a genuinely finite-parameter regime
(the witness is pinned against the right edge and starts among the first 19
sites), while `H1` is the regime where the witness has a 20-term completion
inside the certified window.

## Truth of the hypotheses

Both are true. `W(3,20) = 389` is a known theorem (Kouril, FPGA SAT), and the
pin records it as `Green14.W_3_20`; hence `389` is in
`mixedMonoAPGuaranteeSet 3 20`, which is exactly the conclusion of the step for
every colouring. Each `Hk` is the step with one extra assumption, so each is
strictly weaker than the step and true. This file proves neither `H1` nor `H2`;
it only reduces the step to them.

## Referee risk

* The split is a dichotomy (`D` vs `not D`), which the guidelines could read as
  an `H or not H` split. Mitigation: the case predicate is positional content
  of the witness, not one of the two conclusions; both `Hk` are strictly weaker
  than the step, and the boundary branch has concrete finite content (18
  positions).
* `H1` keeps most of the difficulty: it is the step plus an existence
  assumption, so it may itself be about as hard as the step.
* `H2` is small in parameters but still quantifies over all colourings of 389
  sites; the parameter bound does not by itself make it decidable by hand.
* No risk of falsity: both `Hk` are consequences of the true step, so a
  refutation is impossible.

## Confidence

* `main` compiles: high. It is first-order logic only (`obtain`, `by_cases`,
  `exact`) and the statements are copied from the parent module's shapes. Lean
  is disabled locally, so elaboration was not machine-checked.
* `H1`, `H2` true: high (they follow from `W(3,20) = 389`).
* `H1`, `H2` provable in the near term: low. Both remain van der Waerden-type
  statements; `H2` is the better candidate because its witness positions are
  one of 18 explicit pairs.
