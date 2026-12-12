# Independent review — CBOR canonical ordering (SYN-07)

**Reviewer role:** adversarial, non-synthesizer, read-only.
**Worktree reviewed:** `C:\Users\Dhane\frontier-execution\2026-11-25\wt\cbor` (branch `exec/2026-11-25-cbor`, HEAD `f961b7d`).
**Report reviewed:** `C:\Users\Dhane\frontier-execution\2026-11-25\reports\cbor.md`.
**Date:** 2026-11-25. **Host:** Windows 11 IoT Enterprise LTSC, build 10.0.26100, x86-64.
**Interpreter:** `C:\Users\Dhane\frontier\.venv\Scripts\python.exe` 3.11.15, used read-only with `-B`
and `PYTHONDONTWRITEBYTECODE=1`. Nothing was installed, edited, committed, pushed, or fetched.

---

## Verdict

**REVISE.**

The oracle defect is **genuinely repaired as an instrument**: the two rule implementations are
correct, the corpus does discriminate §4.2.1 from §4.2.3, every expected byte string reproduces
under three mechanically distinct derivations, and the historical blind spot is reproduced and
quantified exactly. I re-ran the corpus self-check, the committed-vector audit, the full
three-library matrix and the 24 tests, and they all reproduce.

The **§4.2.3 attribution is supported for cbor2 6.1.4** and **supported only on the measured
corpus for ciborium 0.2.2**, not as the general claim the report makes. I found a concrete,
reproducible counterexample where ciborium 0.2.2's `CanonicalValue` comparator emits the
**§4.2.1** order: `{-129: 1, 1000: 0}` in canonical mode produces `a2 1903e8 00 3880 01`, while
§4.2.3 requires `a2 3880 01 1903e8 00`. The corpus contains no key in `[-256, -129]`, so this
defect is invisible to it. The report's headline ("every implementation that offers a
canonical/deterministic form implements §4.2.3") and its recommended replacement claim
(§14.1) therefore overstate the evidence.

Nothing below overturns the central result (the committed vectors are blind and carry §4.2.3
bytes under a §4.2.1 label). The required revisions are scoping and one missing control vector.

---

## 1. What was re-run

| Step | Command (working directory) | Result |
|---|---|---|
| Corpus self-check | `python -B ordering_corpus.py` (`wt\cbor\cbor-cross-impl\ordering`) | exit 0, `CORPUS VALID`, 16 ordering + 7 raw, 11 discriminating, 5 controls |
| Corrupt-oracle audit | `python -B audit_committed_vectors.py <tmp>\audit_rerun.json --cbor2` (same dir) | 111/111 fields equal, 3 discriminating, committed canonical 108×4.2.1 / 111×4.2.3, cbor2 canonical matches committed field 111/111 |
| Full matrix | `python -B run_ordering_matrix.py --out <tmp>\ordering_matrix_rerun.json --drivers <evidence>\libdrivers --ciborium-version 0.2.2` (same dir) | attribution table identical to report §8.1 (see §4) |
| Mission tests | `python -B -m pytest tests\test_cbor_ordering_oracle.py -q -p no:cacheprovider` (`wt\cbor`) | 24 passed |
| Recorded full suite | parsed `evidence/cbor/pytest_full.xml` | 419 tests, 4 failures, 0 errors, 151 skipped, 197.7 s |

Temporary outputs were written to `%TEMP%\cbor-review\`, outside the worktree and outside
`evidence/`. `git status --short` in the worktree shows only two untracked additions
(`cbor-cross-impl/ordering/`, `tests/test_cbor_ordering_oracle.py`); **no historical artifact was
modified**, as the report claims.

---

## 2. The two ordering oracles (task 1)

### 2.1 Implementation check

`cbor-cross-impl/ordering/rfc8949_ordering.py`:

- `cmp_lex` (lines 179–197) is byte-by-byte, first difference decides, shorter proper prefix
  first. This is exactly the rule in RFC 8949 §4.2.1 ("bytewise lexicographic order of their
  deterministic encodings"; the RFC's implementation note at lines 1436–1442 confirms no
  well-formed encoded key can be a prefix of another).
- `cmp_length_first` (lines 198–203): compares `len()` first, then delegates to `cmp_lex`. This is
  exactly §4.2.3 items 1–2.
- `order_key_bytes` (208–234) runs a hand-written insertion sort and cross-checks against
  Python's `sorted`, raising on disagreement. The primary path does not use `bytes` ordering; the
  cross-check does, which is a genuine (if weak) second derivation of the same comparator.
- The module imports only `math` and `struct`; it does not import `cbor_oracle.py` or any CBOR
  library. I confirmed the stated source hashes:
  `rfc8949_ordering.py` = `945530e7…902d` and `ordering_corpus.py` = `21519811…3848`, matching
  `evidence/cbor/oracle_hashes.txt`.

### 2.2 Minimal pair 100 vs −1, by hand

- `100` → major type 0, argument 100 ≥ 24 → one-byte argument: `18 64` (2 bytes).
- `-1` → major type 1, argument `-1 - n = -1` ⇒ n = 0, inline: `20` (1 byte).
- §4.2.1 compares bytes: `0x18 < 0x20` ⇒ **100 first** ⇒ `a2 18 64 00 20 00`.
- §4.2.3 compares lengths: 2 > 1 ⇒ **−1 first** ⇒ `a2 20 00 18 64 00`.

The corpus's `min_100_vs_neg1` expected values are exactly those, and the two byte strings are
different, so the vector discriminates. Confirmed independently by the parser and by direct
measurement (§4).

### 2.3 External anchor: the RFC's own two example orders

I checked the corpus's two eight-key orders against the fetched RFC text
(`evidence/cbor/rfc8949.txt`, 185 226 bytes, SHA-256 `f1164a5b…214a`):

- §4.2.1, lines 1420–1434: `10` (0x0a), `100` (0x1864), `-1` (0x20), `"z"` (0x617a),
  `"aa"` (0x626161), `[100]` (0x811864), `[-1]` (0x8120), `false` (0xf4).
- §4.2.3, lines 1549–1566: `10`, `-1`, `false`, `100`, `"z"`, `[-1]`, `"aa"`, `[100]`.

`ordering_corpus.py::rfc_both_example_orders` reproduces both lists verbatim, and its expected
hex strings are the correct concatenation of key||value for values 0..7. This is the strongest
part of the corpus because it is anchored to text the worker did not author.

### 2.4 Independence assessment (partial)

The "three derivations" are not three independent implementations: derivation 2 (the parser's
rule check) and derivation 3 (the re-encoder) share `cmp_lex`/`cmp_length_first`. A systematic
comparator bug would be caught only by the hand-typed `order_4_2_1`/`order_4_2_3` lists
(derivation 1) and by the RFC's printed example. The RFC example is external and correct, so the
anchor holds — but the claim in §5.1 that "all three must agree" overstates the independence of
derivations 2 and 3. This is a documentation issue, not a defect in the result.

---

## 3. Does the corpus actually discriminate? (task 1, adversarial search)

### 3.1 No mislabelled vector found

All 11 vectors marked discriminating have different `expected_4_2_1` and `expected_4_2_3` byte
strings, and `validate_corpus` + `test_every_discriminating_vector_refutes_the_other_rule` confirm
that each string fails the other rule. The five controls have identical expected values under
both rules and satisfy both. I re-derived by hand: `min_1000_vs_text_z`, `nested_map_values`,
`map_key_is_map_vs_false`, `map_key_is_nested_map`, `array_key_vs_false`, `text_vs_bytes_keys`,
`mixed_all_lengths`, `tag_key_vs_neg1`, `boundary_int_widths` — all correct, all genuinely
discriminating.

### 3.2 A real coverage gap: the lexicographic tie-break is barely tested

Every discriminating vector presents its equal-length key groups in **ascending** lexicographic
order in the item's insertion order. Consequences:

- The 4.2.1 expected bytes for `min_100_vs_neg1`, `min_1000_vs_text_z`, `rfc_both_example_orders`,
  `nested_map_values`, `map_key_is_map_vs_false`, `array_key_vs_false`, `boundary_int_widths` are
  precisely what a **non-sorting** encoder produces from the forward input order. That is why the
  report's "accidental 6/11 and 7/11" column exists — the corpus was written in 4.2.1 order for
  those vectors.
- For §4.2.3, a **stable sort by encoded length only** (no lexicographic tie-break) would
  reproduce **all 11** discriminating expected strings, because equal-length keys are always
  presented ascending.

The only vector that forces a tie-break is `control_equal_length_text_tiebreak`
(`"ab","aa","ac"` → `626161, 626162, 626163`). Both canonical implementations pass it, so their
comparators do tie-break for **text**. There is **no** equivalent control with equal-length
**integer** keys presented in reverse order (e.g. `3, 1, 2`). This does not misattribute any
measured cell, but it means the corpus proves "length-first ordering" more strongly than it proves
the full §4.2.3 rule. Adding one reverse-ordered integer control would close it.

I could not find any vector where the corpus fails to discriminate; I did find this vector class
where it does not discriminate a *weaker but plausible* implementation from the full rule.

---

## 4. Rule attribution, re-measured (task 2)

The re-run reproduces report §8.1 exactly:

```
impl         mode       rule               inv     421  423  div  n/a
cbor2        default    INSERTION_ORDER    no        6    0    2    3
cbor2        canonical  4.2.3              yes       0    8    0    3
cbor-x       default    INSERTION_ORDER    no        7    0    4    0
cbor-x       canonical  UNMEASURED         ?         0    0    0   11
ciborium     default    INSERTION_ORDER    no        7    0    4    0
ciborium     canonical  4.2.3              yes       0   11    0    0
```

Cell statuses in `ordering_matrix.json` match report §8.2 row for row. No cell carries a `PASS`
label; `NOT_TESTED` (cbor-x canonical, 16 cells) and `NOT_EXPRESSIBLE` (cbor2, 3 vectors) are
used correctly. The input-order probe (13/16 probes for cbor2, 16/16 for the others) shows
non-invariance for all three default modes and full invariance for both canonical modes, which is
the right way to separate sorting from accidental insertion-order agreement.

### 4.1 cbor2 6.1.4 canonical = §4.2.3 — **confirmed**

8 measured discriminating vectors all match §4.2.3, none matches §4.2.1, output is order-invariant,
and 3 vectors are honestly `NOT_EXPRESSIBLE` (unhashable map keys; the Python `0 is False` key
collision in `mixed_all_lengths`, recorded with reason `duplicate or colliding Python key False`).
I additionally probed the length boundaries the corpus does not cover, against the §4.2.3 oracle:

| keys | cbor2 canonical | §4.2.3 oracle | match |
|---|---|---|---|
| −129 vs 1000 | `a23880001903e800` | same | yes |
| −256 vs 1000 | `a238ff001903e800` | same | yes |
| −257 vs 1000 | `a21903e80039010000` | same | yes |
| 255 vs 256, 65535 vs 65536, 23 vs 24, −24 vs −25 | — | — | yes |
| text 23 bytes vs 24 bytes | — | — | yes |

cbor2 canonical is length-first at every boundary I tried.

### 4.2 ciborium 0.2.2 canonical = §4.2.3 — **refuted as a general claim**

On the 11 measured discriminating vectors the driver's canonical output matches §4.2.3 exactly,
and it is order-invariant. But the comparator is not §4.2.3-compliant in general.

**Counterexample (reproduced):**

```
input : {"mode":"canonical","data":{"t":"map","pairs":[[-129,1],[1000,0]]}}
ciborium 0.2.2 driver -> a2 1903e8 00 3880 01      (1000 first)
RFC 8949 §4.2.3        -> a2 3880 01 1903e8 00      (-129 first)
```

Derivation: `-129` ⇒ major type 1, n = 128 ⇒ `38 80`, **2 bytes**. `1000` ⇒ `19 03 e8`, **3 bytes**.
§4.2.3 sorts the shorter first, so −129 must precede 1000. ciborium emits the §4.2.1 bytewise order
instead (`0x19 < 0x38`), i.e. the canonical mode produced the *other* rule on this pair.

**Root cause** (verified in the crate source, `ciborium-0.2.2/src/value/integer.rs:40-68`):
`Integer::canonical_len` returns **3** for negative integers in `[-256, -129]`:
`u8` and `i8` conversions fail, `i16` succeeds, so it falls into the 3-byte branch. The actual
preferred encoding of −129…−256 is `0x38` + one byte = 2 bytes. With `[-129]` and `[1000]` both
claimed length 3, the tie-break "positive is higher than negative" puts 1000 first.

I mapped the exact window with the driver:

| key vs 1000 | ciborium canonical order | §4.2.3 correct? |
|---|---|---|
| −128 (`387f`, 2 B) | −128 first | yes |
| −129 (`3880`, 2 B) | 1000 first | **no** |
| −256 (`38ff`, 2 B) | 1000 first | **no** |
| −257 (`39 01 00`, 3 B) | 1000 first | yes |

The crate's own documentation (`src/value/canonical.rs:26-32`) claims RFC 8949 §4.2.3 "as errata",
so this is a library bug relative to its stated intent, not a deliberate choice. It is exactly the
kind of thing that makes a driver-side comparator an unsafe oracle for a blanket claim.

**Impact on the report:** none of the 16 corpus vectors contains a key in `[-256, -129]`, so every
measured cell stands. The general statement in §8.1 ("every implementation that offers a
canonical/deterministic form implements §4.2.3 length-first") and the recommended claim in §14.1
("cbor2 6.1.4 and ciborium 0.2.2 (driver-sorted) implement §4.2.3") are not supported. The correct
claim is: "ciborium 0.2.2's comparator matches §4.2.3 on the measured vectors; it deviates from
§4.2.3 for negative keys in [−256, −129]."

The report's §12.4 open question asked the right question but identified the wrong risk area: it
flagged text keys compared by UTF-8 byte length "which can differ at the 23/24-byte head
boundary". That is a non-issue — encoded length is `content_length + head_width`, and head width
is non-decreasing, so content-length order and encoded-length order are identical for text (I
tested 23 vs 24 bytes: cbor2 matches §4.2.3; ciborium's text branch is equivalent by the same
argument). The real integer window was not exercised.

### 4.3 cbor-x 1.6.9 has no canonical mode — **confirmed**

- `README.md` option list (lines ~200–218) has no canonical/sort option; `index.js`, `encode.js`,
  `decode.js` contain no key-sorting code (the only `sort` is `idsToInsert.sort(...)` in the
  pack/offset path). An `Encoder({useTag259ForMaps:false})` fed a `Map` preserves insertion order
  (verified: reversing the pairs changes the bytes for 14/16 vectors).
- The 16 `NOT_TESTED` canonical cells are correct: not PASS, not FAIL.

One scope note the report lacks: cbor-x's default encoder has records enabled, so a plain JS
**object** is encoded as a tag-57343 record (`d9dfff…`), not a CBOR map, and the module-level
`encode()` of a `Map` emits `d9 01 03` + map. The driver feeds `Map` objects with
`useTag259ForMaps:false`, which is the only path that yields a bare map. "cbor-x default =
insertion order" is therefore a statement about `Map` inputs; for JS objects, property
enumeration (integer keys ascending) applies. This does not change the ordering conclusion.

### 4.4 The historical defect — **confirmed, independently re-measured**

`evidence/cbor/old_runner_run/results/matrix.tsv` vs the committed `results/matrix.tsv`:

- committed: `lib_cbor2` canonical 111 PASS; default 93 PASS / 14 SPEC_AMBIGUITY / 4 SPEC_VIOLATION;
  `lib_cbor_x` and `lib_ciborium` have real values.
- evidence re-run at HEAD: the cbor2 222 cells reproduce **identically**; the other 333 cells are
  `ERROR` because the cbor-x/ciborium drivers used by the original run no longer exist.

So the report's §7.2 sentence enumerating cbor2's numbers is accurate, but the following
conclusion — "The matrix is reproducible" — is true of only 222 of 555 cells. The cbor-x and
ciborium columns of the committed matrix remain unreproduced (consistent with
`fnd-2026-0013`'s own note that 101 canonical cells rested on hand-written Rust that was never
committed). This should be stated.

The audit itself is sound and reproduces exactly:
`111/111` committed fields equal, `3` discriminating (`map_mixed_lengths`,
`map_rfc_4_2_3_example`, `map_mixed_types`), committed canonical matches 4.2.1 on 108 and 4.2.3
on 111, cbor2 canonical matches the committed field 111/111. The 108/111 reconciliation in the
report is correct, and it matches the correction recorded in `fnd-2026-0013` (stale vectors after
commit `8148462`, never regenerated) — this is independent re-measurement, not agreement with the
artifact.

---

## 5. Raw-decoder observations (task 3)

Re-ran the simple-value probes myself:

| bytes | cbor2 6.1.4 | cbor-x 1.6.9 | ciborium 0.2.2 |
|---|---|---|---|
| `f8 14` | REJECTED (`invalid two-byte sequence for simple value`) | ACCEPTED → `false` | ACCEPTED → `Bool(false)` |
| `f8 15` | REJECTED | ACCEPTED → `true` | ACCEPTED → `Bool(true)` |
| `f8 16` | REJECTED | ACCEPTED → `null` | ACCEPTED → `Null` |
| `f8 17` | REJECTED | ACCEPTED → `undefined` | ACCEPTED → `Null` |
| `f7` | ACCEPTED → `undefined` | ACCEPTED → `undefined` | ACCEPTED → `Null` |
| `f8 20` | ACCEPTED → `CBORSimpleValue(32)` | REJECTED (`No packed values available`) | REJECTED (`Semantic(...)`) |
| `f8 ff` | ACCEPTED → `CBORSimpleValue(255)` | REJECTED | REJECTED |

RFC text verified in the fetched source:

- §3.3 (lines 869–875): "An encoder MUST NOT issue two-byte sequences that start with 0xf8 … and
  continue with a byte less than 0x20 (32 decimal). **Such sequences are not well-formed.**"
- §10 (lines 2450–2452): "A CBOR decoder, by definition, only accepts well-formed CBOR."

The report's §3 citation and its §8.3 table are accurate. Its scoping is also right: the §3.3
sentence is an encoder MUST NOT plus a definitional statement about well-formedness; a decoder that
accepts the item is accepting not-well-formed CBOR, but calling that a per-decoder MUST violation
would need §10 read as a requirement rather than a definition. Reporting it as an observation
requiring separate review, outside the ordering mission, is the correct epistemic level. The
ciborium `f8 20` explanation ("`ciborium::Value` has no simple-value variant") is directionally
right; the observed error text is `Semantic(None, "invalid type: simple, expected known simple
value")`, which is a data-model mapping, not a well-formedness check.

The report keeps this separate from the ordering conclusion. Agreed — no contamination.

---

## 6. Confounders checked (task 4)

| Confounder | Finding |
|---|---|
| Python `0 == False` key collapse | `mixed_all_lengths` is `NOT_EXPRESSIBLE` for cbor2 in both modes with the correct reason. Verified: `to_python` raises before encoding; the cell is not counted as measured. |
| Unhashable map keys | `map_key_is_map_vs_false`, `map_key_is_nested_map`, and the nested map in `mixed_all_lengths` are `NOT_EXPRESSIBLE` for cbor2 only; cbor-x and ciborium measure them. Correct — the API limitation is a measurement, not a skip. |
| `True`/`1` key collision | Not present in any vector; no hidden collapse. |
| text vs bytes keys | Python `str`/`bytes` are distinct; `text_vs_bytes_keys` is expressible by cbor2 and measures `DIVERGENT` (insertion) / `4.2.3` (canonical). |
| cbor-x API flags | `useTag259ForMaps:false` + `Map` inputs. Legitimate; see the scope note in §4.3. The claim that the module-level default adds `d9 01 03` is verified (`d90103a21864002000`). |
| ciborium data model | No `Undefined`, no `Simple`; `f8 17` → `Null`, `f8 20` → `Semantic`. Recorded as a data-model limitation, not a conformance claim. Correct. |
| Ordered-map preservation | ciborium `Value::Map(Vec<(Value,Value)>)` preserves order in default mode; cbor-x `Map` preserves order. Verified by the reversal probe. |
| Unmeasured marked PASS | **None found.** The matrix vocabulary has no `PASS`; `NOT_TESTED` and `NOT_EXPRESSIBLE` are used and excluded from attribution (`attribution()` only counts measured statuses). The report's tables carry no PASS for an unmeasured cell. |
| Test failures | `pytest_full.xml`: 419/4/0/151. The four failures are `test_asn1_der_canonicalization::{test_adapters_exist,test_matrix_agreement}` and `test_utf8_strict_validation::{…}`; those files reference `asn1-cross-impl/adapters/go_asn1.exe` and `utf8-cross-impl/adapters/*.exe`, none of which exist on this host, and neither file imports the ordering module. Pre-existing environment failures, as claimed. |

---

## 7. Report claims that do not survive review

1. **§8.1 "Answer to H2/H2′: every implementation that offers a canonical/deterministic form
   implements §4.2.3 length-first, not §4.2.1 bytewise"** — false for ciborium 0.2.2 on
   `{-129, 1000}`. Must be scoped to the measured corpus.
2. **§14.1 "The defensible replacement claim is 'cbor2 6.1.4 and ciborium 0.2.2 (driver-sorted)
   implement §4.2.3'"** — the ciborium half needs the `[-256, -129]` caveat, or the recommended
   claim should cite only cbor2 and describe ciborium as "matches §4.2.3 on the measured vectors".
3. **§7.2 "The matrix is reproducible"** — only the 222 cbor2 cells reproduce; the 333
   cbor-x/ciborium cells are `ERROR` in the evidence run because the original drivers are gone.
4. **§12.4 text 23/24-byte hypothesis** — a non-issue (encoded length is monotone in content
   length); the real comparator defect is the integer branch.
5. **§4.3 "the 16 vectors cannot prove universal behaviour"** is the correct limitation, but it
   is stated as a generic caveat rather than being applied to the ciborium claim in §8.1/§14.1.
6. **§5.1 "three independent derivations"** — derivations 2 and 3 share the comparators; the only
   external anchor is the RFC's printed example, which is correct.
7. Minor: `§8.3` renders cbor-x's invalid-UTF-8 preview as `"?"`; the actual output is `"�"`
   (U+FFFD). Cosmetic.

Everything else I checked in §7.1, §7.3, §7.4, §8.1, §8.2, §8.3, §10 and §11 reproduces exactly
from the evidence files and from my own runs.

---

## 8. Verdict detail (task 5)

**Is the oracle defect genuinely repaired?**

Yes, as an instrument. The old defect is exactly stated and independently reproduced: the
committed 111-vector set has identical `oracle_deterministic_hex` and `oracle_canonical_hex`
values, only 5 vectors target map-key ordering, only 3 of those can discriminate, and those 3
carry the §4.2.3 order under a §4.2.1 label. The replacement (`rfc8949_ordering.py` +
`ordering_corpus.py`) is correct, independent of `cbor_oracle.py`, self-validating, and produces a
matrix that reproduces on this host. No historical artifact was rewritten, consistent with the
operation's rule 3.

Caveat: the repair is **not integrated** — the stale vectors and the old matrix remain in place.
The report defers that to the orchestrator, which is defensible, but until it happens the
repository still contains the defective instrument. The report's title ("oracle defect … repaired")
should not be read as "the committed experiment now measures the right thing".

**Is the §4.2.3 attribution supported?**

- cbor2 6.1.4: **yes**, on 8 measured discriminating vectors plus independent boundary probes.
- ciborium 0.2.2 (driver-side): **partially** — supported on the measured vectors, refuted as a
  general property by `{-129, 1000}`.
- cbor-x 1.6.9: **yes**, "no canonical mode" is supported; its canonical cells are correctly
  `NOT_TESTED`.

---

## 9. Required revisions

1. Record the ciborium counterexample (`{-129:1, 1000:0}` → `a2 1903e8 00 3880 01`; §4.2.3 wants
   `a2 3880 01 1903e8 00`) with the `canonical_len` root cause, and scope §8.1/§14.1 accordingly.
   Either add a `-129` vs `1000` vector to the corpus (it would turn ciborium canonical into
   `DIVERGENT`/`MIXED` and expose the deviation) or state explicitly that the driver-side
   comparator is a §4.2.3 *approximation* with a known negative-integer defect.
2. Add one control with equal-length keys presented in reverse lexicographic order (integers, e.g.
   `3, 1, 2`) so the §4.2.3 tie-break is tested independently of text.
3. Correct §7.2: only the cbor2 222 cells of the historical matrix reproduce; the rest were
   re-run as `ERROR`.
4. Replace the §12.4 text-23/24 hypothesis with the integer `[-256, -129]` window.
5. Add the cbor-x object-vs-`Map` scope note (§4.3 here).
6. Rephrase §5.1's "three independent derivations" to name the RFC's printed example as the only
   external anchor.

None of these changes the measured matrix, the minimal-pair proof, or the historical-defect
reconciliation.

---

## 10. Strongest counterargument to the report

> The report's headline is that every implementation with a canonical form implements §4.2.3.
> But ciborium 0.2.2's canonical mode, driven exactly as the mission drove it, emits the **§4.2.1**
> byte order for `{-129: 1, 1000: 0}` — the one pair that the corpus's own rules say must differ.
> A corpus that cannot see this is not yet a general test of §4.2.3; it is a test of length-first
> ordering on 16 selected shapes. The three-lineage claim that replaced `fnd-2026-0013` therefore
> has two legs (cbor2, cbor-x) that survive and one (ciborium) that holds only where it was
> measured.

This is a scoping failure, not a fabrication: the report already lists "ciborium's canonical mode
is driver-side" and "16 vectors cannot prove universal behaviour" as limitations, and §12.4 asks
whether the comparator agrees for all key types. The defect is that the answer was left open when
a decisive probe was one vector away.

---

## 11. Limits of this review

- I used the prebuilt `cbor-order-driver.exe` (mtime 11:48:36, after `src/main.rs` 11:46:36) and the
  existing cbor-x install; I did not rebuild either. The observed behaviour matches the crate
  source I read, so the counterexample is not a stale-binary artifact.
- I did not run the full 419-test suite; I verified the recorded `pytest_full.xml` and the four
  failures' cause. I ran the 24 mission tests.
- I did not fetch any external source; the RFC text used is the one in `evidence/`, whose SHA-256
  matches the digest recorded in `obs-2026-0062`.
- Single host, single run, single version per implementation, as the report already states.
- I did not audit `cbor-cross-impl/runner/run_matrix.py`'s verdict vocabulary beyond the aggregate
  counts; the report's use of it is descriptive, not evidentiary.

---

## 12. Dissent preserved

I agree with the report that the committed vector set is blind and mislabelled, and that cbor2
6.1.4 is length-first. I disagree with the generalisation to ciborium and with the reproducibility
sentence. I did not find any fabricated result, any unmeasured PASS, or any edited historical
artifact.

**Verdict: REVISE.** The oracle repair is real; the ciborium attribution must be narrowed and the
corpus extended by one vector before the "§4.2.3 implementation" claim is promoted.
