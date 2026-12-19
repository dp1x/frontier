# Prover playbook (Phase 10, Lean v4.33.1)

Binding instructions for every prover, reduction and counterexample agent in the
math firehose. The goal is a CI-green, `#oma_guard`-verified submission, not a
plausible-looking tactic shotgun.

## Non-negotiables

- Target fidelity first: read the exact declaration (`type_of% @<decl>` pins it)
  from the pinned sources (formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`,
  Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`). Never weaken or restate a
  target to make it provable.
- Banned in submissions: `sorry`, `admit`, `axiom`, `native_decide`,
  `decide := true`, `#eval`, double quotes (`"`). `lint.py` rejects them.
- Axiom gate: the submitted theorem may depend only on `propext`,
  `Classical.choice`, `Quot.sound`. `sorryAx`, `Lean.ofReduceBool` and
  `Lean.trustCompiler` fail the gate.
- Cite only premises that exist at the pin. A theorem present only on
  formal-conjectures `main` is not citable. If a lemma is adapted from LTS Wiki,
  keep `-- Source: <GitHub link> (via LTS Wiki)`.
- No local Lean on this host: every kernel check happens in GitHub Actions
  (`ubuntu-latest`, `.github/workflows/math-firehose.yml`).

## Two-stage strategy (always in this order)

### Stage 1 - deterministic automation sweep

Try the cheap, deterministic closers first, one at a time (not a `first`
shotgun), where each is valid for the goal:

```
grind
aesop
omega
simp
norm_num
simp_all
linarith
nlinarith
ring
positivity
tauto
field_simp
grobner            -- replaces the retired polyrith
linear_combination <expr>
```

Before writing any lemma name, query the real libraries:

```
python math-firehose/premise_search.py "<pattern>" --source loogle
python math-firehose/premise_search.py "<prose>"  --source leansearch
```

Loogle is limited to 3 requests / 30 s; responses are cached under
`R:\firehose\api-cache\premise\`, so repeat queries are free. Leansearch may
return HTTP 500: that is reported, never fatal.

### Stage 2 - manual proof

Only after Stage 1 fails:

1. Read the exact target definition and every helper it unfolds (in the pinned
   source, not from memory).
2. Read the Round-N CI diagnostics: `math-firehose/lean_diagnostics.py` emits
   `{file, line, col, severity, error_type, message, goal_state}`. Use the exact
   `goal_state` to choose the next tactic.
3. Write the proof in small, checkable steps; prefer existing Mathlib lemmas
   found via Loogle over invented names.
4. Never resubmit an unchanged file: a no-op fix burns a round.

## Closed-loop rounds

`ci_loop.py` pushes a `firehose/batch-*` branch, the workflow fans out one Linux
runner per file, and diagnostics come back per candidate. Up to 4 rounds:

```
Round 1 -> parse goal_state -> fix -> Round 2 -> ... -> Round 4
```

Stop early only when the target is green or when the diagnostics show the gap
is unformalized heavy theory (record why in the failure ledger
`math-firehose/ledgers/failures.jsonl`).

## Reporting

For each candidate report: id, round, verdict, closing tactic(s), exact error
type if failed, and whether the remaining gap is tactic-level, missing Mathlib
lemma, CI limit, or target difficulty. No success claim without a green
`#oma_guard` + axiom-gate transcript.
