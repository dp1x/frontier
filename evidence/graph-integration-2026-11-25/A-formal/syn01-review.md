# SYN-01 — Independent formal review

**Reviewer role:** independent formal reviewer (adversarial; mandate to disprove).
**Review target:** `reports/syn01.md` — (a) the claim that the extracted `EkCheck`
model admits `okKey 5 (zeroEk 5)`; (b) the claim that the formal gate is weaker
than documented.
**Worktree:** `wt/syn01` (read-only for this review; nothing edited, staged,
committed, pushed or fetched).
**Date:** 2026-11-25.
**Lean toolchain:** `leanprover/lean4:v4.22.0` (the only toolchain installed).

---

## Verdict

**REVISE.**

- **Claim (a) — PASS.** Independently reproduced. `okKey 5 (zeroEk 5)` is
  kernel-checked; the axiom inventory is exactly `[propext, Quot.sound]`; there
  is no `sorryAx`, no `native_decide`/`Lean.ofReduceBool`, no
  `Classical.choice`. The extraction is faithful on every definition `okKey`
  uses. I could not construct a refutation, and the two refutation routes that
  exist both *strengthen* the claim (see §3).
- **Claim (b) — PASS with one mischaracterised bullet.** Four of the five
  sub-claims are confirmed exactly; the `vrf-2026-0017` bullet names a field
  that does not exist in the repository's own schema and understates the real
  defect. An additional gate weakness the report missed is recorded in §4.7.
- **Report as a deliverable — needs correction.** One cited evidence file does
  not exist; one numeric claim mixes units; the added CI step is described as a
  "regression test" when it is a frozen snapshot that cannot track the model.
  None of these affect the truth of claim (a).

No re-proof is required.

---

## 1. Re-run of the Lean check (task 2)

Command (exactly the report's reproduction, with the elan binary explicit):

```powershell
elan run leanprover/lean4:v4.22.0 lean `
  C:\Users\Dhane\frontier-execution\2026-11-25\evidence\syn01\EkParamCounterexample.lean
```

Actual output, verbatim:

```text
evidence\syn01\EkParamCounterexample.lean:46:27: warning: unused variable `ek`

Note: This linter can be disabled with `set_option linter.unusedVariables false`
evidence\syn01\EkParamCounterexample.lean:71:14: warning: This simp argument is unused:
  dec_zero

Hint: Omit it from the simp argument list.
  simp [ebit, d̵e̵c̵_̵z̵e̵r̵o̵,̵ ̵bit]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
okKey_five : okKey 5 (zeroEk 5)
'okKey_five' depends on axioms: [propext, Quot.sound]
EXITCODE=0
```

So the report's §5 transcript is faithful except that it mentions only "warnings
about unused simp arguments" and omits the `unused variable 'ek'` warning at
`EkParamCounterexample.lean:46:27`.

**Axiom inventory: confirmed.** `[propext, Quot.sound]` and nothing else.
`propext`/`Quot.sound` enter through `funext` (the `hz` and `hfun` steps). No
`sorryAx`, no `Lean.ofReduceBool`, no `Classical.choice`, no `Lean.trustCompiler`.
`decide` is not used anywhere in `okKey_five`, so no kernel-evaluation axiom is
in play; the only `decide` in the file is `ek5_length`, an unused closed Nat
computation.

**Byte identity of the two copies:** the evidence copy and the in-worktree copy
are identical, SHA-256 `27BDA133AD0AE0E592E7FC056662EC829169E3C9189D58738650B1B99890F737`
in both cases. So the file that was run is the file that was added.

---

## 2. Definition-by-definition comparison (task 1)

Source lines are from `wt/syn01/formal/Formal/`; extracted lines from
`evidence/syn01/EkParamCounterexample.lean` (identical to
`wt/syn01/formal/Formal/EkParamCounterexample.lean`).

| Definition | Source | Extracted | Verdict |
|---|---|---|---|
| `bit` | `ByteEncode.lean:39` | `:19` | **Identical** `(x / 2 ^ j) % 2` |
| `wsum` | `ByteEncode.lean:76` `∑ t ∈ Finset.range N, G t * 2^t` | `:20-22` structural recursion | **Different syntax, same function** — see §2.1 |
| `gbit` | `ByteEncode.lean:259` | `:28` | **Identical** |
| `seg` | `ByteEncode.lean:275` | `:31-32` | **Identical** (given `wsum`) |
| `dec` | `ByteEncode.lean:285` | `:34` | **Identical** `seg B i % 3329` |
| `ebit` | `ByteEncode.lean:288` | `:36` | **Identical** |
| `encByte` | `ByteEncode.lean:295` | `:38-39` | **Identical** (given `wsum`) |
| `Ek` | `EkCheck.lean:232` | `:41` | **Identical** `abbrev Ek (k) := Fin (384*k+32) → Nat` |
| `ekBytes` | `EkCheck.lean:244-245` | `:43-44` | **Identical**, including `dif` hypothesis `h` |
| `EkTypeCheck` | `EkCheck.lean:318` `:= True` | `:46` `:= True` | **Identical** |
| `eq7_1` | `EkCheck.lean:361-362` | `:48-49` | **Identical** |
| `okKey` | `EkCheck.lean:542-543` | `:51-52` | **Identical** |

Nothing used by `okKey` was dropped: `ekSeg` and `nCoeff` are only proof aids,
and `LengthCheck` (`canonicalLength`, `MLKEMParam`) is not reachable from
`okKey`'s definition.

### 2.1 The `Finset.sum` → recursive `wsum` substitution

This is the one deliberate change, and it is **not** a semantic mismatch. Three
independent arguments, in increasing strength:

1. **The source proves the recursion itself.** `ByteEncode.lean:78-81`

   ```lean
   theorem wsum_succ (G : Nat → Nat) (N : Nat) :
       wsum G (N + 1) = wsum G N + G N * 2 ^ N := by
     unfold wsum
     exact Finset.sum_range_succ _ _
   ```

   plus `wsum G 0 = 0` (by `simp`) is exactly the extracted definition's
   equation set. By induction on `N` the `Finset.sum` function and the
   structurally recursive function are *the same function* on every input the
   model can reach (`N = 12` and `N = 8`). The extracted definition is not a
   weakening; it is the source's own `wsum_succ` read right-to-left.

2. **The substitution is not load-bearing for this theorem.** `okKey_five`
   evaluates `wsum` only on the constant-zero function (`wsum_zero 12` and
   `wsum_zero 8`). It never inspects a nonzero positional sum. So even a
   *wrong* `wsum` would give the same result, provided it maps zero to zero.

3. **Demonstrated, not asserted (R3 in §3).** I replaced `wsum` with
   `wsumBad _ _ := 0` — a blatantly wrong positional sum — duplicated
   `seg`/`dec`/`encByte`/`eq7_1`/`okKey` on top of it, and the same statement
   still kernel-checks. See `okKeyBad_all`.

**Consequence for the report's threat list.** Limitation 1 ("the extraction
replaces `Finset` summation with a recursive sum") is the *weakest* of the real
threats — it is discharged by argument 1 — and limitation 2 ("the original
`okKey` may have additional typeclass/coercion behaviour") is discharged by the
textual identity of the other eleven definitions. The report under-hedges
elsewhere (see §5), which matters more.

### 2.2 One structural difference that is not semantic

The extraction drops `namespace Fips203` and declares `bit`, `wsum`, `gbit`,
`seg`, `dec`, `ebit`, `encByte`, `Ek`, `ekBytes`, `EkTypeCheck`, `eq7_1`,
`okKey`, `zeroEk` at the **root namespace**. The repository's only precedent for
this technique, `formal/ekcheck_arith_probe.lean:68`, wraps the same definitions
in `namespace Probe`. This is harmless today (the file is outside the CI import
closure — see §4.6 — and nothing imports it), but the file sits inside
`formal/Formal/`, so a future `import Formal.EkParamCounterexample` would inject
root-level `bit`/`seg`/`dec` into another module's namespace. Cosmetic, recorded
for completeness; it does not affect any claim in the report.

---

## 3. Attempted refutation (task 3)

I built three independent variants in a scratch file outside the worktree
(`%TEMP%\syn01-review\ReviewProbe.lean`, no imports, core Lean) and compiled
them with the same toolchain. All exit 0.

### R1 — the counterexample is stronger than the report claims

```lean
theorem okKey_all (k : Nat) : okKey k (zeroEk k)
-- 'okKey_all' depends on axioms: [propext, Quot.sound]
```

The model admits **every** `k : Nat`, including `k = 0` (a 32-byte,
coefficient-free key: `eq7_1` is vacuous because the quantifier `y < 384*0` is
empty) and `k = 5`. The report's `k = 5` is an *instance*, not the extremum. The
gap is total, not an edge case. This does not refute the report; it makes the
headline understated.

### R2 — the counterexample depends on exactly one missing conjunct

```lean
def Admissible (k : Nat) : Prop := k = 2 ∨ k = 3 ∨ k = 4
def okKeyPS (k : Nat) (ek : Ek k) : Prop := Admissible k ∧ okKey k ek

theorem not_okKeyPS_five : ¬ okKeyPS 5 (zeroEk 5)
theorem okKeyPS_two      :   okKeyPS 2 (zeroEk 2)
```

Adding the admissibility conjunct the model lacks makes `k = 5` uninhabited
while `k = 2` stays inhabited. So the counterexample's entire content is "the
parameter `k` is unconstrained"; it is not evidence about the byte/bit model,
and it is not evidence about `k = 2, 3, 4`.

### R3 — the result is insensitive to the `wsum` substitution

```lean
def wsumBad (_G : Nat -> Nat) (_N : Nat) : Nat := 0
theorem okKeyBad_all (k : Nat) : okKeyBad k (zeroEk k)
-- 'okKeyBad_all' depends on axioms: [propext, Quot.sound]
```

A deliberately wrong positional sum reproduces the result. This discharges the
only extraction risk the report raises (§2.1 above) and simultaneously shows
that the counterexample carries no arithmetic content at all.

### Could `okKey 5` be uninhabited in the original?

No. `Ek 5` is `Fin 1952 → Nat` by `abbrev`; `zeroEk 5` inhabits it; `EkTypeCheck
5 _` is `True`; every `ekBytes` read is `0 < 256`; and `eq7_1 5 (zeroEk 5)`
reduces to `0 = 0` at every covered index. This is decidable by hand without
Lean, and the only `wsum` fact it needs is `∑ 0 * 2^t = 0`, which holds for the
source's `Finset.sum` by `simp`. **The proof is valid.**

### Normative anchor (checked against the primary source, not the report)

- `localdocs/refs/fips203.pdf` PDF p.45, §7.2: "1. (Type check) If ek is not an
  array of bytes of length 384𝑘 + 32 for the value of 𝑘 specified by the
  relevant parameter set, then input checking failed." — **quoted correctly** in
  `EkCheck.lean:26-28`.
- PDF p.48, Table 2: exactly three parameter sets, with 𝑘 = 2, 3, 4.
- PDF p.48, Table 3: encapsulation-key byte counts 800 / 1184 / 1568.
- PDF p.38 footnote 1: "the module dimension 𝑘 ∈ {2,3,4} ⊂ 𝔹".

So `k = 5` (1952 bytes) is not an approved parameter set, and the report's
*substance* is correct. Its *wording* is not — see §5.2.

---

## 4. Formal-gate claims (task 4)

| # | Report claim | Evidence | Verdict |
|---|---|---|---|
| a | `formal/axioms.txt` lists seven theorems; six depend on `[propext, Classical.choice, Quot.sound]`, `step1_length_injective` on `[propext, Quot.sound]` | `formal/axioms.txt:1-7` — seven lines; line 6 is the only one without `Classical.choice` | **Confirmed exactly** |
| b | The workflow regenerates `axioms.txt` but never diffs it; a changed inventory leaves the job green | `formal.yml:46-58` writes `formal/axioms.txt`; `:59-66` uploads it; no `git diff`, no comparison step. Repo-wide grep: `axioms.txt` appears only in `formal.yml` and in prose records | **Confirmed** |
| c | `lake update` + `.gitignore` excludes `formal/lake-manifest.json`, so the closure is unpinned | `formal.yml:35` runs `lake update`; `.gitignore:82-83` excludes `formal/.lake/` and `formal/lake-manifest.json`; `git ls-files formal/lake-manifest.json` is empty (untracked) | **Confirmed in fact, overstated in degree** — see §4.3 |
| d | The elan installer is fetched and executed unpinned | `formal.yml:26-27`: `curl -sSfL https://elan.lean-lang.org/elan-init.sh` then `sh elan-init.sh -y`; no checksum, no signature | **Confirmed** |
| e | `vrf-2026-0017` has no `verification_execution` field and no commands | No such field exists in `localdocs/schemas/verification.schema.json` or anywhere in the repo. The artifact *does* record one command (`vrf-2026-0017.yaml:58`, `python tools/lint_artifacts.py`) and two CI run IDs | **Mischaracterised** — see §4.5 |
| f | `formal/ekcheck_arith_probe.lean` is not built by the workflow | `formal/Formal.lean:1-4` does not import it; grep finds no import anywhere; `formal/ekcheck_arith_probe.lean:5-7` states the exclusion is deliberate | **Confirmed but weak evidence** — see §4.6 |

### 4.3 On "unpinned"

`formal/lakefile.lean:9-10` pins Mathlib to the git tag `v4.22.0`:

```lean
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.22.0"
```

What is *not* pinned is the resolved **commit** (a tag is movable) and the
Mathlib olean cache. `formal.yml:33-34` documents the choice in a comment. So
the accurate statement is "commit-unpinned, tag-pinned", not "unpinned". The
consequence the report draws — a Mathlib change would silently alter the axiom
transcript — is real and is not mitigated by the tag.

### 4.5 On `vrf-2026-0017` — the report names a field that does not exist

The verification schema (`localdocs/schemas/verification.schema.json`) defines
`method`, `result`, `command`, `environment`. There is no `verification_execution`
anywhere in the repository. Running the schema against the artifact:

```text
ERRORS 3
 path= []  msg= 'result' is a required property
 path= []  msg= 'environment' is a required property
 path= ['status']  msg= 'current' is not one of ['pass', 'fail', 'inconclusive']
HAS result: False
HAS environment: False
HAS command: False
HAS verification_execution: False
```

So the real defect is *worse* than the report says (the artifact is
schema-invalid, missing two required fields) and *different* from what the report
says (it does contain a command, at `:58-60`; it lacks the *Lean* command). The
report's criticism is true in spirit — there is no reproducible Lean command
transcript, only external run IDs `39024541620` / `39033020854` — but the
specific wording is wrong and should be replaced.

### 4.6 On `ekcheck_arith_probe.lean`

The fact is correct, but the probe's own header (`:4-7`) says it is deliberately
EVIDENCE and never built, and `missions/completed/msn-2026-0021.yaml:80` records
the underlying behaviour as a known constraint: "A new module is silently
skipped by CI unless it is imported from `formal/Formal.lean` (verified
empirically: `lean_lib` builds the import closure of the root module, not a
filesystem glob)." So this bullet is a documented scope decision, not a new gate
defect. The *general* import-closure weakness is real and was previously
exploited; the specific probe is a poor witness for it.

### 4.7 Additional gate defect the report missed (found by this review)

`formal.yml:37-39`:

```bash
lake build 2>&1 | tee build.log
echo "BUILD_EXIT=${PIPESTATUS[0]}"
test ${PIPESTATUS[0]} -eq 0
```

The third line can never observe the build's status. `PIPESTATUS` is reset by
every command, so by the time `test` expands `${PIPESTATUS[0]}` it holds the exit
status of the intervening `echo` (always 0). Reproduced locally with Git Bash
under `set -e`:

```text
$ bash -e pipe.sh
BUILD_EXIT=1
REACHED_AFTER_TEST
SCRIPT_EXIT=0
```

i.e. a failing pipeline prints `BUILD_EXIT=1` and the `test` still passes. With
`-o pipefail` the pipeline would abort under `-e` before the line is reached, so
the line is redundant; without `pipefail` it is a no-op. Either way it does not
perform the check it appears to perform. The job's only real guards are the two
substring greps at `:40-41` — heuristics on the log text, not on an exit code.
This is a stronger instance of "the gate is weaker than documented" than three
of the five bullets the report lists, and it should be the headline gate
finding.

One mitigation worth recording: `lake update`, `lake exe cache get!` and
`lake build` are separate script commands and would abort under `-e` on their own
failure; only the *piped* `lake build` escapes. A Lean compile error normally
emits `error:` and is caught by `:41`. So the practical exposure is a build
failure whose log does not contain the substring `error`.

---

## 5. Overstatement and defects in the report

### 5.1 A cited evidence file does not exist

`reports/syn01.md:8` cites `evidence/syn01/lean_check.txt`. That file is absent;
`evidence/syn01/` contains only `core_test.lean` (71 bytes) and
`EkParamCounterexample.lean` (3 314 bytes). A recursive search of the whole
operation root finds no `lean_check*` file. The transcript in §5 of the report is
*accurate* — I reproduced it byte-for-byte modulo the omitted warning — but the
artifact it points at was never written. Under CONTEXT.md §3 ("a missing result
is never PASS") this is a defect even though the result itself holds.

### 5.2 Units error in the headline result

`reports/syn01.md:71`:

> "- `Ek 5` has `384*5+32 = 1952` bytes, which is not a FIPS 203 parameter set
> (512, 768, 1024)."

512 / 768 / 1024 are **parameter-set designations and security categories**, not
byte lengths (FIPS 203 p.48, Tables 2-3). The correct statement is: 1952 is not
one of the approved encapsulation-key lengths **800 / 1184 / 1568**. The
category error does not change the conclusion but it is exactly the kind of
sloppiness the repository's evidence rules exist to catch.

### 5.3 The added CI step is not a regression test

`reports/syn01.md:95` calls the new file "a standalone, Mathlib-free **regression
check**", and `:107` records it as a "**Regression test** for the counterexample
— Added to `formal.yml`". It is neither.

`formal/Formal/EkParamCounterexample.lean` imports nothing and contains its own
private copies of `Ek`, `ekBytes`, `EkTypeCheck`, `eq7_1`, `okKey`. The workflow
step (`formal.yml:42-45`) compiles that copy. Therefore:

- If `formal/Formal/EkCheck.lean` is repaired — e.g. `okKey` gains an
  `Admissible k` conjunct, which is the report's own recommended next action —
  the new step still passes, because it never reads `EkCheck.lean`.
- It can only fail if the frozen snapshot is itself edited or the toolchain
  changes.

It is a *snapshot* of the defect, not a check of the model. That is a legitimate
artifact (a reproducible witness), but calling it a regression test overstates
it: the CI gate gains no coupling to the thing being fixed. The report's §13
recommendation ("add the counterexample step") would need a step that either
imports the real module or asserts against it.

### 5.4 "The formal gate is weaker than 'kernel-accepted' suggests"

`reports/syn01.md:80`. The bullets that follow support "the **axiom and
reproducibility** layer of the gate is weaker than documented", not "kernel
acceptance is weaker". The kernel check itself is `lake build` on the `Formal`
library (`formal.yml:29-41`) and it is a genuine kernel check. The report's own
caveat at `:88` ("recorded as observations, not as proof that the committed
transcript is wrong") limits the damage, but the topic sentence should be
narrowed to the axiom/reproducibility layer.

### 5.5 Minor

- `reports/syn01.md:61`: "warnings about unused simp arguments" omits the
  `unused variable 'ek'` warning (`EkParamCounterexample.lean:46:27`). The
  warning is inherited from `EkCheck.lean:318` (`EkTypeCheck` ignores `ek`) and
  is itself a small piece of evidence for the report's thesis — the type-check
  predicate does not consume the key.
- `reports/syn01.md:75`: "This is the same gap that `vrf-2026-0017` names".
  Correct, and checkable: `vrf-2026-0017.yaml:65-68` lists "EkTypeCheck remains
  the constant True", "k is not restricted to {2,3,4}", "No theorem links
  EkCheck's Nat k to LengthCheck's MLKEMParam". This means the SYN-01 result is a
  *kernel-checked formalisation of an already-recorded residual limitation*, not
  a newly discovered defect. The report says so; a reader skimming the status
  line ("COUNTEREXAMPLE FOUND") may not.
- Worktree staging: `git ls-files --stage formal/Formal/EkParamCounterexample.lean`
  returns blob `e69de29` (the empty blob) — the file is **intent-to-add**, not
  staged. `git diff --cached --stat` is empty. An orchestrator that runs
  `git commit` without `git add` on that path would commit a 0-byte file. Worth
  flagging at integration time.

---

## 6. What I could not verify

1. **That `formal/Formal/EkCheck.lean` compiles under Mathlib.** `formal/.lake`
   does not exist and no local Mathlib is present; `msn-2026-0021.yaml:78`
   forbids a local `lake build` ("NEVER run `lake build` locally (re-downloads
   ~5.5 GB)"), and AGENTS.md routes this to CI. I therefore cannot independently
   confirm kernel acceptance of the *original* module. What I can confirm is
   that the definitions the counterexample copies are textually identical to the
   committed source, so the counterexample transfers if and only if the source
   builds — and `vrf-2026-0017` plus, as I confirmed, all seven
   `axioms.txt` theorem names resolving to top-level theorems in the current
   `EkCheck.lean` (`eq7_1_accept:383`, `eq7_1_reject:485`,
   `old_hypothesis_false_k2:751`, `unbounded_reencode_disagrees_at_768:879`,
   `seed_region_unconstrained:596`, `step1_length_injective:326`,
   `okKey_iff_eq7_1:545`) are consistent with that having happened.
2. **That `formal/axioms.txt` was produced by the cited CI run.** Not
   reproducible offline; the transcript is name-consistent with the current
   source but its provenance rests on `vrf-2026-0017`'s run IDs.
3. **CI execution of the new step.** Not run (no push authorisation, and running
   it in CI is the orchestrator's call). I did verify the step's two
   preconditions locally: `formal/lean-toolchain` is a single LF-terminated
   line (`.gitattributes` forces `eol=lf`), so `$(cat lean-toolchain)` expands
   without a stray `\r`; and the file compiles with exactly the toolchain the
   step selects.
4. I did not search the whole filesystem for a Mathlib copy; the decisive
   evidence is the absent `formal/.lake` plus the recorded compute constraint.

---

## 7. Required corrections (minimum for PASS at re-review)

1. Delete the `evidence/syn01/lean_check.txt` reference at `reports/syn01.md:8`,
   or write the file from an actual run (the transcript I reproduced is
   available and correct).
2. Replace `reports/syn01.md:71` with: "1952 is not one of the approved
   encapsulation-key lengths 800 / 1184 / 1568 (FIPS 203 Table 3, p.48)."
3. State the result in its strongest true form: `∀ k : Nat, okKey k (zeroEk k)`
   (kernel-checked; R1), not just `k = 5`.
4. Reword `reports/syn01.md:95` and `:107`: the file is a frozen snapshot /
   reproducible witness, not a regression test; it does not track
   `EkCheck.lean`.
5. Replace the `verification_execution` bullet (`:85`) with the accurate
   finding: `vrf-2026-0017` is schema-invalid (missing required `result` and
   `environment`; `status: current` is not in the schema's enum) and records no
   Lean command, only external run IDs.
6. Add the `PIPESTATUS` defect (§4.7) to the gate list; it is the strongest
   item available.
7. Narrow the topic sentence at `:80` to the axiom/reproducibility layer.
8. Note at integration time that the new file is intent-to-add with an empty
   index blob.

**Preserve unchanged:** the `Finset.sum` analysis (§2.1) is correct and should
stay; the report's limitations 3-5 are accurate and well stated; the negative
result (that the model is *not* shown unsound for `k = 2, 3, 4`) is correctly
recorded and must not be dropped when the wording is tightened.

---

## 8. Strongest counterargument (steelman)

The proof survives, but its **significance** is narrower than the status line
suggests, and two facts establish that:

1. `okKeyBad_all` shows the same theorem holds when `wsum` is replaced by the
   constant-zero function. The counterexample therefore contains **zero
   arithmetic content**; it is a fact about the *signature* `okKey : (k : Nat) →
   Ek k → Prop` and the *definition* `EkTypeCheck := True`, not about the
   byte/bit model that `ByteEncode.lean` spends 450 lines proving things about.
2. `okKey_all` shows `k = 5` is not special: **every** `Nat` is admitted,
   including `k = 0`, whose `eq7_1` is vacuous.

So the honest description is: *the model's §7.2 predicate is parameter-generic
and has no parameter-set admissibility hypothesis; `zeroEk` inhabits it for every
`k`*. That is a true and useful observation, and it is exactly what
`vrf-2026-0017.yaml:65-68` already recorded in prose. It is **not** evidence that
the model mis-states FIPS 203 for any approved parameter set: for each fixed
`k`, `Ek k := Fin (384*k+32) → Nat` encodes step 1 exactly as the specification
states it ("length 384𝑘 + 32 for the value of 𝑘 specified by the relevant
parameter set"), and the choice of the relevant parameter set is the caller's
obligation, not the predicate's. A reader who takes "COUNTEREXAMPLE FOUND" to
mean the formalisation is unsound or vacuous would be misled; the report guards
against this in limitation 3, but the headline and §6 do not.

---

## 9. Evidence index

| Artifact | Lines | What it establishes |
|---|---|---|
| `wt/syn01/formal/Formal/EkCheck.lean` | 232, 244-245, 318, 361-362, 542-543 | `Ek`, `ekBytes`, `EkTypeCheck := True`, `eq7_1`, `okKey` — the compared definitions |
| `wt/syn01/formal/Formal/ByteEncode.lean` | 39, 76, 78-81, 259, 275, 285, 288, 295 | `bit`, `wsum`, `wsum_succ`, `gbit`, `seg`, `dec`, `ebit`, `encByte` |
| `evidence/syn01/EkParamCounterexample.lean` | 19-52, 88-102 | extraction and `okKey_five` |
| `wt/syn01/formal/axioms.txt` | 1-7 | seven-theorem transcript |
| `wt/syn01/.github/workflows/formal.yml` | 26-27, 35, 37-41, 42-45, 46-58, 63-66 | installer, `lake update`, dead `PIPESTATUS`, new step, transcript, upload |
| `wt/syn01/.gitignore` | 82-83 | `formal/.lake/`, `formal/lake-manifest.json` excluded |
| `wt/syn01/formal/lakefile.lean` | 9-10 | Mathlib tag pin `v4.22.0` |
| `wt/syn01/knowledge/verifications/vrf-2026-0017.yaml` | 36-59, 65-68 | verification steps, one lint command, residual limitations |
| `wt/syn01/localdocs/schemas/verification.schema.json` | required list | `result`, `environment`, `command`; no `verification_execution` |
| `wt/syn01/localdocs/refs/fips203.pdf` | p.45, p.48, p.38 fn1 | §7.2 step 1 text, Tables 2-3, `k ∈ {2,3,4}` |
| `wt/syn01/missions/completed/msn-2026-0021.yaml` | 78-80, 164-172 | no local `lake build`; import-closure constraint |
| `%TEMP%/syn01-review/ReviewProbe.lean` | 90-156 | R1 `okKey_all`, R2 `okKeyPS`, R3 `okKeyBad_all` (outside the repo; not evidence for promotion) |

## 10. Reproduction

```powershell
$op = 'C:\Users\Dhane\frontier-execution\2026-11-25'
# 1. re-run the counterexample
elan run leanprover/lean4:v4.22.0 lean "$op\evidence\syn01\EkParamCounterexample.lean"
# 2. re-run the reviewer probes
elan run leanprover/lean4:v4.22.0 lean "$env:TEMP\syn01-review\ReviewProbe.lean"
# 3. schema-check the verification artifact
$env:PYTHONDONTWRITEBYTECODE='1'
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B -c "import json,yaml,jsonschema; \
 s=json.load(open(r'$op\wt\syn01\localdocs\schemas\verification.schema.json')); \
 d=yaml.safe_load(open(r'$op\wt\syn01\knowledge\verifications\vrf-2026-0017.yaml')); \
 print([e.message for e in jsonschema.Draft202012Validator(s).iter_errors(d)])"
# 4. shell-semantics check for the dead PIPESTATUS assertion
#    pipe.sh:  set -e ; false | tee /tmp/t.log ; echo "BUILD_EXIT=${PIPESTATUS[0]}" ;
#              test ${PIPESTATUS[0]} -eq 0 ; echo REACHED_AFTER_TEST
bash -e pipe.sh
```
