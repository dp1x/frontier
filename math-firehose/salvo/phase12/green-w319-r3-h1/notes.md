# Green14.W_3_19.R3.H1

**Verdict: stopped. No proof of `H1` is submitted.**

## 1. Target and exact statement form

- Target: the step target `H1` of
  `math-firehose/lean/oma/reductions/Green14.W_3_19.R3.lean` (lines 31-35 of
  the source; also vendored at
  `math-firehose/salvo/phase12/sources/Green14.W_3_19.R3.lean`).
- It is declared as `def H1 : Prop`, not as a theorem. Therefore
  `type_of% @OMA.R_Green14_W_3_19_R3.H1` is literally `Prop`, and a literal
  reading of the template would be vacuous. For step targets the OMA guard
  takes the proposition itself (`#oma_guard proof OMA.solution
  OMA.R_Green14_W_3_19_R3.H1`, without `@`; see
  `math-firehose/lean/oma-guard/oma_guard.lean` lines 14-15 and the
  `wp-ryser-h2` precedent in this salvo). The meaningful deliverable
  statement is:

  ```
  theorem OMA.solution : OMA.R_Green14_W_3_19_R3.H1 := by ...
  ```

## 2. Back-translation

`H1` says: let `w : ℕ → Bool` be a two-colouring of the 348 sites `0,…,347`
(`true` = red). Suppose

1. there is no red 3-term arithmetic progression inside the window,
   `∀ a d, 0<d → a+2d<348 → ¬(w a ∧ w (a+d) ∧ w (a+2d))`; and
2. every 19-term arithmetic progression inside the window contains a red
   site, `∀ a d, 0<d → a+18d<348 → ∃ t<19, w (a+t·d)`.

Then no red site has index `≡ 6 (mod 19)`.

Because `348 = 18·19 + 6`, the residue-6 sites of `[0,348)` are
`6, 25, …, 329` (18 sites); the 19th one is the right endpoint `348` itself,
which lies outside the window. So `H1` says: *in every 348-site avoiding
colouring, residue class 6 is empty* (equivalently, the only red site of that
class is the endpoint 348). This is a classification statement about the
extremal colourings of the van der Waerden number `W(3,19) = 349`.

## 3. Why the source file's own machinery cannot supply it

- `interior_mask_cover` (line 388) and `six_boards` (line 457) take
  `rules : ∀ w, (no red 3-AP) → (every 19-AP hit) → (¬ hit 6 ∧ pair
  exclusions)` as an **input**. `H1` is exactly the `¬ hit 6` component of
  `rules`, and `six_boards` is invoked in `main` with `one := H1` (lines
  2751-2753).
- `remaining_boards` needs `H3` and `H4`; `some_progression` and `main` need
  `H1`, `H2`, `H3`, `H4` (lines 2718, 2761).
- `board_69950` (line 2664) is the only fully proved board exclusion. It
  requires `w 0 = true`, `w 348 = true` and a support mask
  `x%19 ∈ {1,2,3,4,5,8,12,16}` for every interior red site. A counterexample to
  `H1` has a red site of residue 6, so it can never satisfy that support
  condition; the theorem cannot be instantiated against `H1`.
- `lower_witness` (line 195) only shows `348 ∉ mixedMonoAPGuaranteeSet 3 19`,
  i.e. that extremal colourings exist. It does not classify them.

## 4. Stage-1 automation sweep

No local Lean exists on this host (Windows ARM64), so no tactic transcript
could be produced; nothing here is kernel-checked.

Per goal shape, the sweep is in any case not a closer:

- `grind`, `aesop`, `tauto`, `simp`, `simp_all`: the goal is a `∀ w : ℕ → Bool`
  statement with a 348-bit combinatorial hypothesis and no library lemma about
  `W(3,19)`-extremal colourings to feed them.
- `decide`/`decide +kernel` (the technique the source file uses for its finite
  masks, e.g. `enumerate_masks`, `mask_reflection`): does not apply. The
  quantifier ranges over functions `ℕ → Bool`; even after reducing to
  `Fin 348 → Bool` the search space is `2^348`.
- `omega`, `linarith`, `nlinarith`, `ring`, `norm_num`, `positivity`,
  `field_simp`, `groebner`, `linear_combination`: arithmetic closers for goals
  that are not arithmetic.
- `by_contra` only turns the goal into "there is a class-6 red site", which is
  precisely the hard configuration; see §5.

## 5. Stage-2 manual analysis

- **Easy structural consequences of the hypotheses** (all provable, all too
  weak): `hit19` with `d = 1` says every 19 consecutive sites contain a red;
  with `d = 19` and `a ∈ {0,…,5}` it says each of the residue classes
  `0,…,5` is occupied (they have exactly 19 sites in the window).
- **Local analysis.** A red site of class 6 must be accompanied by another red
  site in every 19-AP containing it. I checked the purely local version: on a
  37-site neighbourhood around a red centre, with no red 3-AP and with every
  19-AP containing the centre required to contain another red. That instance
  is satisfiable (e.g. red = {0,18,19}), so there is no local contradiction.
  Any proof must use the global length-348 structure.
- **Shift normalization.** If a class-6 site `i` is red, shifting the window by
  `19·(i/19)` (a shift that preserves both avoidance conditions, via
  `shift_window`) moves it to site `6` of a window of length
  `348 − 19·(i/19)` (between 25 and 348). This is proved in `attempt.lean`.
  It does not give a descent: the shortest case (length 25, red at 6) is
  satisfiable, e.g. red = {6}, so the normal form cannot be pushed to a
  contradiction.
- **Four-window symmetry.** `four_hits` maps a class-6 red site to the classes
  `6, 18, 5, 0` in the four oriented windows, and `reverse_window` /
  `shift_window` preserve the hypotheses. All four classes stand or fall
  together (`banned` in `interior_mask_cover` uses the same `¬ hit 6` rule for
  all of them); there is no descent among them.
- **Machine certificate.** The only route the source file uses for the hard
  boards is `certificate_sound` plus traces discharged by `decide +kernel`.
  An exhaustive SAT search for a counterexample (the full CNF has 348
  variables, ~30k ternary 3-AP clauses and ~3.2k 19-AP clauses, plus the
  target clause "some class-6 site is red") was started with z3 5.5.0
  (bundled with the host's KiCad Python), a hand-written DPLL/CDCL and
  WalkSAT. The exact searches did not terminate in this session; the
  stochastic search found no counterexample. No truth value of `H1` is
  claimed from this.

## 6. Confidence

- That `H1` is true: about 0.8. It is a subgoal of the reduction whose `main`
  theorem is a correct proof of `Green14.W_3_19`, so the upstream development
  proves it; but I could not verify it independently, and a reduction
  transcription error cannot be excluded.
- That I can produce a kernel-checked proof in this environment: about 0.02.
  The only realistic route is a regenerated machine certificate, which needs a
  working Lean and CI.

## 7. Remaining goal

Exactly the target, with nothing assumed:

```
∀ w : ℕ → Bool,
  (∀ a d : ℕ, 0<d → a+2*d<348 →
     ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
  (∀ a d : ℕ, 0<d → a+18*d<348 →
     ∃ t : Fin 19, w (a+t.val*d)=true) →
  ¬ ∃ i : ℕ, i<348 ∧ w i=true ∧ i%19=6
```

Blocking theory: this is the classification of the extremal colourings of
`W(3,19) = 349`. It needs an exhaustive, machine-checked case analysis of the
kind carried out for the other boards in the source file; no hand proof and no
reusable in-file lemma is available for it.

## 8. What `attempt.lean` contains

The import `OMAReductions.R_Green14_W_3_19_R3` and one fully proved helper,
`shift_class6`: a class-6 red site in a 348-window normalizes by a
hypothesis-preserving shift to site 6 of a shorter window. There is no
`OMA.solution` declaration: an incomplete proof would not compile, and a proof
of the literal `type_of% @H1` (which is `Prop`) would be vacuous and is not
submitted.
