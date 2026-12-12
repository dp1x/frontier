# CBOR — Canonical CBOR ordering: oracle repair and discriminating corpus

**Operation:** `frontier-exec-2026-11-25` · **Mission:** CBOR · **Worker:** execution
**Worktree:** `C:\Users\Dhane\frontier-execution\2026-11-25\wt\cbor` (branch `exec/2026-11-25-cbor`, HEAD `f961b7d`)
**Status:** **CORRECTED** — the oracle defect is diagnosed, reproduced and repaired; the corpus now discriminates the two RFC 8949 orderings, and every reported library cell was measured.

**Revision 2026-11-25 (after independent review):** the review (`reviews/cbor-review.md`,
verdict REVISE) found a ciborium counterexample outside the original corpus. Its vector is now
in the corpus and measured (§8.4); the ciborium attribution and the recommended claim are
scoped accordingly (§8.1, §14); a reverse-ordered integer control closes the tie-break gap
(§8.2); the derivations' independence and the historical-matrix reproducibility sentences are
corrected (§5.1, §7.2); and the cbor-x `Map`-vs-object scope note is added (§5.4).

The repair is an **instrument**, not an integration: the committed vectors, the committed
matrix and the historical artifacts are untouched, so the repository still contains the
defective experiment until the orchestrator adopts this one (§14.1).

---

## 1. Task

Repair the canonical-CBOR experiment's oracle defect and produce a corpus that provably
discriminates RFC 8949 §4.2.1 (bytewise lexicographic key order) from §4.2.3 (length-first key
order); implement two independent Python ordering oracles; hand-verify every expected byte;
measure every available implementation per cell; never mark an unmeasured cell PASS.

The defect under repair, from `fnd-2026-0013` and `obs-2026-0060`: the committed vector set
records the *same* expected hex in `oracle_deterministic_hex` and `oracle_canonical_hex`, so the
"canonical" column cannot attribute a library to either rule. This report measures that claim
independently rather than inheriting it.

---

## 2. Exact files inspected

| Path | What was taken from it |
|---|---|
| `cbor-cross-impl/oracle/cbor_oracle.py` | the old oracle: `encode_deterministic` (length-first) vs `encode_canonical` (bytewise at HEAD); duplicate-key logic; citation-correction history |
| `cbor-cross-impl/vectors/vectors_map_key_sort.jsonl` | the 5 committed map-key-sort vectors; both expected fields |
| `cbor-cross-impl/vectors/*.jsonl` (all 8 axes) | the full committed 111-vector corpus |
| `cbor-cross-impl/vectors/gen_vectors.py` | how both expected fields are produced (two calls to the same oracle) |
| `cbor-cross-impl/runner/run_matrix.py` | cell model, verdict vocabulary, `INSTRUMENT_QUESTION` guard, expected-field selection |
| `cbor-cross-impl/adapters/lib_cbor2_adapter.py`, `lib_cbor_x_adapter.py`, `lib_ciborium_adapter.py` | prior adapter claims (cbor2 "canonical", cbor-x "no canonical", ciborium "canonical") and the R:\ driver paths that no longer exist |
| `cbor-cross-impl/results/matrix.tsv`, `matrix.jsonl` | the committed 555-cell matrix |
| `knowledge/findings/fnd-2026-0013.yaml` | the rejected finding, its correction block, the 108/111 and 111/111 figures |
| `knowledge/observations/obs-2026-0060.yaml`, `obs-2026-0062.yaml` | what survives the rejection; the `spc-2026-0004` citation defect; the RFC 8949 digest |
| `knowledge/observations/obs-2026-0046.yaml` | the prior decisive vector `{1000: b"x", "z": b"y"}` |
| `tests/conftest.py`, `tests/test_x509_pathlen_oracle.py` | repo test conventions |

Nothing in the canonical checkout `C:\Users\Dhane\frontier` was modified. Its virtual
environment was read (interpreter and installed packages) as the operation requires; nothing
was installed into it and no bytecode was written (`-B`, `PYTHONDONTWRITEBYTECODE=1`).

---

## 3. Specification / source references

Primary source fetched for this mission and hashed:

```
https://www.rfc-editor.org/rfc/rfc8949.txt
185226 bytes
sha256 f1164a5b31a39350ad46abe29b83575eb933ca6c45366989c118b6b1058a214a
```

The digest matches the one recorded independently in `obs-2026-0062`, so this is the same
document the repository previously measured against.

**§4.2 (intro).** "Some protocols may want encoders to only emit CBOR in a particular
deterministic format … Those protocols are free to define what they mean by a 'deterministic
format' … This section defines a set of restrictions that can serve as the base of such a
deterministic format."

This is load-bearing: neither ordering is a universal requirement on CBOR. A library choosing
§4.2.3 is not violating §4.2.1 — it is implementing a different, equally normative protocol
option. No result below is a conformance violation.

**§4.2.1, third bullet (rule 4.2.1).**
> "The keys in every map MUST be sorted in the bytewise lexicographic order of their
> deterministic encodings."

with the RFC's own example order: `10 (0x0a), 100 (0x1864), -1 (0x20), "z" (0x617a),
"aa" (0x626161), [100] (0x811864), [-1] (0x8120), false (0xf4)`.

**§4.2.3, items 1–2 (rule 4.2.3).**
> "1. If two keys have different lengths, the shorter one sorts earlier;
> 2. If two keys have the same length, the one with the lower value in (bytewise) lexical
> order sorts earlier."

with the RFC's own example order: `10, -1, false, 100, "z", [-1], "aa", [100]`.

**Other clauses used.** §3.1 head layout; §3.3 ("An encoder MUST NOT issue two-byte sequences
that start with 0xf8 … and continue with a byte less than 0x20 … Such sequences are not
well-formed"); §5.3.1 (duplicate keys and UTF-8 validity are basic-validity questions a decoder
may or may not act on); §5.6/§5.6.1 (duplicate-key handling is protocol-defined; text and byte
strings are distinct keys); §10 ("A CBOR decoder, by definition, only accepts well-formed CBOR").

---

## 4. Hypothesis

- **H1 (instrument defect).** The committed vector set cannot distinguish §4.2.1 from §4.2.3
  for most vectors, and for the vectors where the rules differ it records the §4.2.3 bytes
  under both field names. Consequence: the recorded "canonical" cells are measurements of
  §4.2.3 mislabelled as §4.2.1.
- **H2 (library behaviour).** At least one implementation's canonical mode implements §4.2.3
  rather than §4.2.1, and this can be attributed only with a corpus that actually discriminates.
- **Competing hypothesis H2′.** The implementations implement §4.2.1, and the apparent
  agreement in the historical matrix is genuine §4.2.1 agreement.

H1 and H2 are both supported below; H2′ is refuted for the canonical modes measured.

---

## 5. Method

### 5.1 Two independent ordering oracles

New module `cbor-cross-impl/ordering/rfc8949_ordering.py`, written from the RFC text and the
Python standard library only. It does **not** import, read or copy
`cbor-cross-impl/oracle/cbor_oracle.py` or any CBOR library; the two Frontier oracles are
deliberately independent so that agreement between them is evidence rather than self-agreement.
Source hashes were recorded before any library source was inspected
(`evidence/cbor/oracle_hashes.txt`):

```
945530e72e0d535c614165d7e17f4154737ba18b215798232eb812148814902d  19804 bytes  rfc8949_ordering.py
a8657f091e058f754a5c648e4aeedae6330e24a8de3f47396868838f0dd05b4c  25325 bytes  ordering_corpus.py
```

Each expected order is derived three ways, and all three must agree or the corpus refuses to run:

1. **Hand-typed expected hex** in `ordering_corpus.py`, assembled from the encoded key bytes
   listed in `order_4_2_1` / `order_4_2_3` for that vector.
2. **A byte parser** (`rfc8949_ordering.inspect`) that re-reads the hand-typed hex, extracts the
   key order actually present in it, and checks that order against the declared list and against
   the rule.
3. **A re-encoder** (`encode_item_with_rule`) using a hand-written byte comparator
   (`cmp_lex`, `cmp_length_first`) driven by a hand-written insertion sort; Python's `sorted`
   is computed alongside as a cross-check and any disagreement raises.

Independence is partial and should be stated as such: derivations 2 and 3 both call the same
`cmp_lex` / `cmp_length_first`, so a systematic comparator bug would survive both. The two
genuinely independent anchors are derivation 1 (key orders written out by hand, not computed)
and the RFC's own printed example orders (§4.2.1 and §4.2.3), which are text this mission did
not author. Both anchors are checked for the eight-key example, and the hand-written `order_*`
lists are checked against the parsed bytes for every vector. The comparators do not use
Python's `bytes` ordering on the primary path.

### 5.2 The corpus

`cbor-cross-impl/ordering/ordering_corpus.py`: **18 ordering vectors** (12 discriminating,
6 controls) and **7 raw vectors** (malformed/edge). Categories: minimal pair, the RFC's own
two example orders, nested maps (map values, map-as-key, two-level map-as-key, array key),
text-vs-bytes, equal-length controls (ascending and reverse-ordered integers), mixed lengths,
tag keys, integer width boundaries including the negative window `-256..-129`, duplicates,
non-preferred encoding, indefinite length, length-first order, invalid UTF-8, truncated item,
two-byte simple value below 32.

A vector is *discriminating* when the two rules produce different bytes for it. The corpus
itself asserts, for every discriminating vector, that the §4.2.1 bytes **fail** the §4.2.3
ordering check and the §4.2.3 bytes **fail** the §4.2.1 check.

### 5.3 Measurement

`cbor-cross-impl/ordering/run_ordering_matrix.py` emits one cell per
(implementation × mode × vector) with status `MATCH_4_2_1`, `MATCH_4_2_3`, `MATCH_BOTH`,
`DIVERGENT`, `NOT_EXPRESSIBLE`, `ERROR`, `NOT_TESTED`. There is no PASS: a PASS would have to
name a rule.

Rule attribution uses only discriminating vectors and additionally runs an **input-order
probe**: each vector is encoded again with its pairs reversed. A sorting encoder must be
invariant; an encoder that changes bytes is preserving insertion order, and any coincidence
with a rule on the forward order is an accident of how the corpus was written.

### 5.4 Implementations

| Implementation | Version | How driven | Canonical mode |
|---|---|---|---|
| cbor2 | 6.1.4 | in-process Python | `canonical=True` (compiled extension) |
| cbor-x | 1.6.9 | Node 24.16.0, `new Encoder({useTag259ForMaps:false})`, `Map` inputs | none exists |
| ciborium | 0.2.2 | Rust driver, `ciborium::value::CanonicalValue` used to sort map entries | **driver-side**; the crate exposes a comparator, not a canonical encoder |

Scope note on cbor-x: the driver feeds `Map` objects with `useTag259ForMaps:false`, which is the
only configuration that yields a bare CBOR map. A plain JavaScript **object** goes through the
record path (`d9dfff…`), and the module-level `encode()` of a `Map` emits `d9 01 03` + map.
"cbor-x default preserves insertion order" is therefore a statement about `Map` inputs; for JS
objects, property enumeration (integer keys ascending) applies. The ordering conclusion is
unaffected either way.

---

## 6. Actual commands executed

Full list with working directories: `evidence/cbor/commands.txt`. The load-bearing ones:

```powershell
# RFC text
Invoke-WebRequest https://www.rfc-editor.org/rfc/rfc8949.txt -OutFile evidence\cbor\rfc8949.txt

# corpus self-check (three derivations)
cd wt\cbor\cbor-cross-impl\ordering
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B ordering_corpus.py

# historical instrument audit
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B audit_committed_vectors.py `
    C:\...\evidence\cbor\committed_vector_audit.json --cbor2

# reproduce the historical runner at HEAD, in a copy under evidence
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B run_matrix.py --vectors ..\vectors --results ..\results

# library matrix
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B run_ordering_matrix.py `
    --out C:\...\evidence\cbor\ordering_matrix.json `
    --drivers C:\...\evidence\cbor\libdrivers --ciborium-version 0.2.2

# tests
$env:PYTHONPATH="<worktree>\src"
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B -m pytest tests\test_cbor_ordering_oracle.py -q -p no:cacheprovider
C:\Users\Dhane\frontier\.venv\Scripts\python.exe -B -m pytest -q --tb=no -p no:cacheprovider
```

Every Python invocation used `-B` and `PYTHONDONTWRITEBYTECODE=1` against the canonical venv
read-only. No package was installed into it. cbor-x and the Rust crate were installed into
`evidence/cbor/libdrivers/`, outside both repositories.

---

## 7. Actual outputs

### 7.1 Is the committed corpus discriminating? — No.

`evidence/cbor/committed_vector_audit.json` (excerpt; the file also holds the per-vector rows)

```json
{
  "total_vectors": 111,
  "committed_deterministic_equals_canonical": 111,
  "rules_discriminate": 3,
  "committed_canonical_matches_4_2_1": 108,
  "committed_canonical_matches_4_2_3": 111,
  "discriminating_vector_ids": ["map_mixed_lengths", "map_rfc_4_2_3_example", "map_mixed_types"]
}
```

Read precisely. Only **5 of the 111 vectors target map-key ordering at all** (the
`map_key_sort` axis); the other 106 are integers, floats, tags, simple values, strings or
non-map containers on which key ordering is not a question. Of those 5, **2 cannot discriminate**
(`map_same_length_lex` has all-equal-length keys; `map_boundary_lengths_1_2_3` has keys whose
length order and byte order coincide: `00 < 1864 < 626161`), and **3 can**. All 111 vectors
record identical expected bytes in both fields, so even the 3 discriminating vectors carried no
discriminating expected value — and the value they do carry is the §4.2.3 order. The committed
instrument is therefore blind twice over: 108 of 111 vectors have nothing to say about the
question, and the 3 that do were recorded with the same answer for both rules.

The same audit reconciles the historical figures exactly, using cbor2 6.1.4 canonical against
each rule recomputed from the item:

```json
{ "vectors": 111, "matches_4_2_1": 108, "matches_4_2_3": 111,
  "matches_committed_canonical_field": 111,
  "not_4_2_1": ["map_mixed_lengths", "map_rfc_4_2_3_example", "map_mixed_types"] }
```

So "cbor2 matches the oracle on 108/111, failing exactly the 3 discriminating vectors" is exact
— if "the oracle" means HEAD's repaired `encode_canonical`. And "cbor2 canonical 111/111 PASS"
in the committed matrix is also exact — if the comparison target is the stale expected field.

### 7.2 The committed matrix: only the cbor2 cells reproduce

Running HEAD's own `run_matrix.py` over copies of the committed vectors (§6) gives 555 cells.
The **222 cbor2 cells reproduce identically**: canonical **111 PASS**, default
**93 PASS / 14 SPEC_AMBIGUITY / 4 SPEC_VIOLATION**, matching
`cbor-cross-impl/results/matrix.tsv` exactly. The remaining **333 cbor-x / ciborium cells are
`ERROR`** in this re-run, because those two adapters shell out to drivers under
`R:\cbor-cohort\` that no longer exist. So the committed matrix is *partially* reproducible:
222 of 555 cells. The unreproduced 333 are consistent with `fnd-2026-0013`'s own note that 101
canonical cells rested on hand-written Rust that was never committed.

That partial reproduction is not the defect under repair; the defect is what the canonical
column measures. But "the matrix is reproducible" without the qualifier would overstate the
evidence, and the cbor-x / ciborium columns of the committed matrix remain unreproduced by this
mission.

### 7.3 The repaired corpus

```
vectors: 18 ordering, 7 raw
discriminating: 12 -> min_100_vs_neg1, min_1000_vs_text_z, rfc_both_example_orders,
  nested_map_values, map_key_is_map_vs_false, map_key_is_nested_map, array_key_vs_false,
  text_vs_bytes_keys, mixed_all_lengths, tag_key_vs_neg1, boundary_int_widths,
  min_neg129_vs_1000
control (rules agree): 6
CORPUS VALID: hand-derived bytes, parser, and oracle agree on every vector
```

### 7.4 Minimal-pair proof

`evidence/cbor/minimal_pair_repro.txt`

```
map {100: 0, -1: 0}
  RFC 8949 4.2.1 (bytewise):  a2 1864 00 20 00   -> a21864002000
  RFC 8949 4.2.3 (length):    a2 20 00 1864 00   -> a22000186400
```

The derivation, stated so it can be checked without running anything:

* `100` encodes as `18 64` (2 bytes; §3.1 additional-information 24, then one argument byte).
* `-1` encodes as `20` (1 byte; major type 1, argument 0, inline).
* §4.2.1 compares **bytes**: first byte `0x18` < `0x20`, so `100` sorts first —
  `a2 18 64 00 20 00`.
* §4.2.3 compares **lengths first**: 2 > 1, so `-1` sorts first —
  `a2 20 00 18 64 00`.
* The two byte strings differ in the order of their two key/value pairs, and the parser
  confirms each fails the other rule (`tests/test_cbor_ordering_oracle.py::test_minimal_pair_100_against_neg1`).

Measured (all three implementations, both input orders):

```
cbor2 6.1.4     canonical forward  -> a22000186400      (4.2.3)
                canonical reversed -> a22000186400      (4.2.3, order-invariant)
                default   forward  -> a21864002000      (insertion order)
                default   reversed -> a22000186400      (insertion order)
cbor-x 1.6.9    default   forward  -> a21864002000      (insertion order)
                default   reversed -> a22000186400
ciborium 0.2.2  default   forward  -> a21864002000      (insertion order)
                canonical          -> a22000186400      (4.2.3)
```

The RFC's own eight-key example is a second, independent proof that the rules differ on a real
item: §4.2.1 prints `10, 100, -1, "z", "aa", [100], [-1], false` and §4.2.3 prints
`10, -1, false, 100, "z", [-1], "aa", [100]`. Both orders are in the corpus as
`rfc_both_example_orders`, and both evaluate exactly as printed.

---

## 8. Results

### 8.1 Rule attribution (discriminating vectors only)

`evidence/cbor/ordering_matrix.json`

| Implementation | Version | Mode | Rule identified | Measured | 4.2.1 | 4.2.3 | Neither | Not measured | Input-order invariant |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| cbor2 | 6.1.4 | canonical | **4.2.3** | 9 | 0 | 9 | 0 | 3 | yes |
| cbor2 | 6.1.4 | default | insertion order | 9 | 6\* | 1 | 2 | 3 | no |
| cbor-x | 1.6.9 | canonical | **UNMEASURED** (no such mode) | 0 | 0 | 0 | 0 | 12 | n/a |
| cbor-x | 1.6.9 | default | insertion order | 12 | 7\* | 1 | 4 | 0 | no |
| ciborium | 0.2.2 | canonical | **MIXED** | 12 | 1 | 11 | 0 | 0 | yes |
| ciborium | 0.2.2 | default | insertion order | 12 | 7\* | 1 | 4 | 0 | no |

\* For the non-sorting modes these are accidental equalities: the corpus happens to list pairs
in §4.2.1 order for those vectors. The reversed-input probe shows the output changes, so the
mode does not sort and the equality carries no rule attribution. Without the probe this column
would have read as a false "§4.2.1 agreement".

The ciborium canonical `MIXED` is the counterexample in §8.4: 11 of 12 measured discriminating
vectors match §4.2.3 and one (`min_neg129_vs_1000`) matches §4.2.1. The exact vector lists are
in `ordering_matrix.json → attribution[*].{MATCH_4_2_1_ids, MATCH_4_2_3_ids}`.

**What the evidence supports.** On the measured corpus, cbor2 6.1.4's canonical mode implements
§4.2.3 on every expressible discriminating vector (9/9), and the reviewer's independent boundary
probes agree at every integer and text boundary tried. ciborium 0.2.2's canonical mode — which is
driver-side, using the crate's public `CanonicalValue` comparator — matches §4.2.3 on 11 of 12
measured discriminating vectors but **deviates from §4.2.3 for negative keys in `[-256, -129]`**
(§8.4). It is therefore *not* correct to say it "implements §4.2.3"; the supported claim is that
it matches §4.2.3 on the measured corpus and fails outside it. cbor-x has no canonical mode, so
its 12 canonical cells are `NOT_TESTED` — not FAIL, not PASS.

So: cbor2 6.1.4 is §4.2.3 (corpus plus independent boundary probes); ciborium 0.2.2 is a §4.2.3
*approximation* with one demonstrated defect window; cbor-x makes no canonical claim at all. The
earlier generalisation — "every implementation that offers a canonical form implements §4.2.3" —
is withdrawn.

### 8.2 Per-vector cell status

`421` = equals the §4.2.1 expected bytes; `423` = equals the §4.2.3 expected bytes;
`both` = control where the rules coincide; `div` = well-formed output equal to neither;
`n/e` = not expressible through that API; `n/t` = no such mode.

| vector | category | discrim | cbor2 def | cbor2 can | cbor-x def | cbor-x can | ciborium def | ciborium can |
|---|---|---|---|---|---|---|---|---|
| min_100_vs_neg1 | minimal_pair | yes | 421 | 423 | 421 | n/t | 421 | 423 |
| min_1000_vs_text_z | minimal_pair | yes | 421 | 423 | 421 | n/t | 421 | 423 |
| rfc_both_example_orders | rfc_example | yes | 421 | 423 | 421 | n/t | 421 | 423 |
| nested_map_values | nested_map | yes | 421 | 423 | 421 | n/t | 421 | 423 |
| map_key_is_map_vs_false | nested_map | yes | n/e | n/e | 421 | n/t | 421 | 423 |
| map_key_is_nested_map | nested_map | yes | n/e | n/e | div | n/t | div | 423 |
| array_key_vs_false | nested_map | yes | 421 | 423 | 421 | n/t | 421 | 423 |
| text_vs_bytes_keys | text_vs_bytes | yes | div | 423 | div | n/t | div | 423 |
| control_equal_length_ints | control | no | both | both | both | n/t | both | both |
| control_equal_length_text_tiebreak | control | no | div | both | div | n/t | div | both |
| control_reverse_ordered_ints | control | no | div | both | div | n/t | div | both |
| control_shorter_key_also_smaller | control | no | both | both | both | n/t | both | both |
| control_single_pair | control | no | both | both | both | n/t | both | both |
| control_empty_map | control | no | both | both | both | n/t | both | both |
| mixed_all_lengths | mixed | yes | n/e | n/e | div | n/t | div | 423 |
| tag_key_vs_neg1 | mixed | yes | div | 423 | div | n/t | div | 423 |
| boundary_int_widths | mixed | yes | 421 | 423 | 421 | n/t | 421 | 423 |
| min_neg129_vs_1000 | integer_window | yes | 423 | 423 | 423 | n/t | 423 | **421** |

Cell totals (108 = 18 vectors × 6 implementation/mode combinations):

```
cbor2    default    INSERTION_ORDER   no   6x 421, 1x 423, 4 both, 4 div, 3 n/e
cbor2    canonical  4.2.3             yes  9x 423, 6 both, 3 n/e
cbor-x   default    INSERTION_ORDER   no   7x 421, 1x 423, 4 both, 6 div
cbor-x   canonical  UNMEASURED        -    18 n/t
ciborium default    INSERTION_ORDER   no   7x 421, 1x 423, 4 both, 6 div
ciborium canonical  MIXED             yes  11x 423, 1x 421, 6 both
```

Two controls exist specifically to defeat weaker encoders:

* `control_reverse_ordered_ints` (`3, 1, 2`, all one-byte keys) requires `01 02 03` with values
  `1 2 0`; a **stable sort by encoded length alone** would preserve `03 01 02` and emit
  `a3 0300 0101 0202`, which the expected `a3010102020300` rejects. Without it, every
  discriminating vector presented its equal-length key groups in ascending order, so a
  length-only sort could have reproduced all of them.
* `control_equal_length_text_tiebreak` does the same for text keys.

`NOT_EXPRESSIBLE` cells are real measurements of an API limit, not skips: cbor2 encodes maps
from Python `dict`s, which cannot hold a map as a key (unhashable) and cannot hold both `0` and
`false` as distinct keys (they are equal in Python). CBOR §5.6.1 says those keys are distinct.
A library that cannot represent them cannot be measured on them.

### 8.3 Raw / malformed vectors (decoder behaviour, outside the ordering question)

`ordering_matrix.json → raw_decoder_cells`

| vector | expected | cbor2 6.1.4 | cbor-x 1.6.9 | ciborium 0.2.2 |
|---|---|---|---|---|
| raw_duplicate_key (`a2 1864 00 1864 01`) | well-formed, duplicate keys | ACCEPTED → `{100: 1}` (last wins) | ACCEPTED → `map{100:1}` | ACCEPTED → both entries preserved |
| raw_nonpreferred_key_0 | well-formed, not preferred serialization | ACCEPTED | ACCEPTED | ACCEPTED |
| raw_indefinite_map | well-formed, indefinite length | ACCEPTED | ACCEPTED | ACCEPTED |
| raw_length_first_order | well-formed, §4.2.3 order | ACCEPTED | ACCEPTED | ACCEPTED |
| raw_invalid_utf8_key (`a1 61 ff 00`) | well-formed, invalid UTF-8 | REJECTED | ACCEPTED (`"\ufffd"`) | REJECTED |
| raw_truncated_map (`a2 1864 00`) | **not well-formed** | REJECTED | REJECTED | REJECTED |
| raw_two_byte_simple_below_32 (`a1 f8 14 00`) | **not well-formed** | REJECTED | **ACCEPTED → `false`** | **ACCEPTED → `false`** |

Acceptance of `f8 14` (and `f8 15`, `f8 16`, `f8 17`) by cbor-x 1.6.9 and ciborium 0.2.2 was
re-confirmed with minimal one-byte probes (`evidence/cbor/probe_simple_values.txt`,
`probe_simple_values_cbor2.json`): both decode all four two-byte forms of
`false`/`true`/`null`/`undefined`, which §3.3 declares not well-formed. This is recorded as an
**observation requiring separate review**, not as a finding: it is outside the ordering mission,
and the strongest citation is the definitional sentence in §10 rather than a per-decoder MUST.

The same probes show the opposite asymmetry for a *well-formed* simple value: `f8 20`
(simple(32), unassigned) is decoded by cbor2 as `CBORSimpleValue(32)`, while cbor-x rejects it
("No packed values available") and ciborium rejects it with a `Semantic` error because
`ciborium::Value` has no simple-value variant. That is a data-model limitation, not a
well-formedness defect, and it is the same reason ciborium decodes `f8 17` (undefined) as
`Null` and `f7` as `Null`.

### 8.4 Counterexample: ciborium 0.2.2 canonical is not §4.2.3 in general

Found by the independent review, reproduced here and now a corpus vector
(`min_neg129_vs_1000`). `evidence/cbor/ciborium_counterexample.txt`.

```
map {-129: 1, 1000: 0}
  RFC 8949 4.2.1 (bytewise):  a2 19 03 e8 00 38 80 01   -> a21903e800388001
  RFC 8949 4.2.3 (length):    a2 38 80 01 19 03 e8 00   -> a23880011903e800

ciborium 0.2.2 canonical, pairs [[-129,1],[1000,0]] -> a21903e800388001
ciborium 0.2.2 canonical, pairs [[1000,0],[-129,1]] -> a21903e800388001
```

The output is order-invariant, so it is a deliberate comparator decision — and it is the
**§4.2.1** order. Derivation: `-129` is major type 1 with argument `-1 - (-129) = 128`, which is
`>= 24`, so it encodes as `38 80` — **2 bytes**. `1000` is `19 03 e8` — **3 bytes**. §4.2.3
requires the shorter key first, so `-129` must precede `1000`; ciborium emits `1000` first.

**Root cause**, read from the crate source
(`ciborium-0.2.2/src/value/integer.rs`, `Integer::canonical_len`):

```rust
if let Ok(x) = u8::try_from(x) { ... }
else if let Ok(x) = i8::try_from(x) { ... }
else if u16::try_from(x).is_ok() || i16::try_from(x).is_ok() { 3 }
```

`i8::try_from(-129)` fails, so the `i16` branch returns **3** for every negative value down to
`-32768`. The preferred encoding of `-129..-256` is `38 xx`, which is **2** bytes. With `-129`
and `1000` both claimed to be length 3, the equal-length tie-break ("negative numbers are higher
in byte-order than positive numbers") puts `1000` first — the bytewise order.

Window probe against `1000` (driver, canonical mode):

| key | encoded | real length | ciborium order | §4.2.3 correct? |
|---|---|---|---|---|
| −128 | `38 7f` | 2 | −128 first (`a2387f011903e800`) | yes |
| −129 | `38 80` | 2 | 1000 first (`a21903e800388001`) | **no** |
| −256 | `38 ff` | 2 | 1000 first (`a21903e80038ff01`) | **no** |
| −257 | `39 01 00` | 3 | 1000 first (`a21903e80039010001`) | yes |

So the defect window is exactly `[-256, -129]`. Outside it the comparator agrees with §4.2.3 on
these probes. cbor2 6.1.4 emits the §4.2.3 bytes for the same vector (`a23880011903e800` for the
corpus values; `a23880001903e801` for the probe's `{-129: 0, 1000: 1}`), and it matches the
§4.2.3 oracle on all ten boundary probes re-run here
(`evidence/cbor/cbor2_boundary_probes.json`): `-128/-129`, `-256`, `-257`, `255/256`,
`65535/65536`, `23/24`, `-24/-25`, and text keys of 23/24 and 24/25 bytes.

The crate's own documentation (`src/value/canonical.rs`) says the comparator follows "RFC 8949
4.2.3 (as errata)", so this is a library defect relative to its stated intent, not a deliberate
choice — but adjudicating it as such is left to a separate mission; here it is used only to
bound the claim. The corpus previously contained no key in `[-256, -129]`, which is why the
deviation was invisible; it now contains one and reports `MIXED` for ciborium canonical.

---

## 9. Files created / changed

New, all under the mission worktree (see `reports/cbor.patch`):

| Path | Purpose |
|---|---|
| `cbor-cross-impl/ordering/rfc8949_ordering.py` | two independent ordering oracles, independent encoder, byte parser and structural checks |
| `cbor-cross-impl/ordering/ordering_corpus.py` | 18 ordering vectors + 7 raw vectors with hand-derived hex and three-derivation validator |
| `cbor-cross-impl/ordering/run_ordering_matrix.py` | per-cell matrix, input-order probe, rule attribution |
| `cbor-cross-impl/ordering/audit_committed_vectors.py` | audits the committed 111-vector set against both rules; optional cbor2 reconciliation |
| `tests/test_cbor_ordering_oracle.py` | 26 tests locking the comparator, parser, corpus, minimal pair, the negative-window counterexample and the reverse-ordered control |

**No historical artifact was modified.** `cbor_oracle.py`, the vector JSONL files,
`results/matrix.tsv`, and every `knowledge/` artifact are untouched. The stale vectors are
evidence of the defect and are preserved as such. `CHECKPOINT.md` at the worktree root records
the build-tree cleanup; it is gitignored by this repository, so it does not appear in the patch.

Disposable drivers and installs live outside both repositories under
`evidence/cbor/libdrivers/` (cbor-x 1.6.9 + its `node_modules`, ciborium 0.2.2 driver source,
`Cargo.lock` and the 303 KB release binary). The 116.2 MB Cargo build tree was deleted in the
same session; `target/` now holds only the binary (0.289 MB).

---

## 10. Test status

```
pytest tests\test_cbor_ordering_oracle.py -q -p no:cacheprovider
..........................                                               [100%]
```

26 tests, all passing: comparator equivalence and permutation invariance, shortest-form heads,
parser ordering verdicts, duplicate detection, not-well-formed detection (`f8 14`, truncation),
corpus three-derivation validity, the minimal pair, the RFC's two printed orders, the
`{-129, 1000}` counterexample's bytes and verdicts, the reverse-ordered integer control, and one
parameterised test per raw vector.

Full suite, whole worktree, `pytest -q --tb=no --junitxml=evidence/cbor/pytest_full.xml`:

```
tests=419  failures=4  errors=0  skipped=151   (197.7 s)
```

The 4 failures are `tests/test_asn1_der_canonicalization.py::{test_adapters_exist,
test_matrix_agreement}` and `tests/test_utf8_strict_validation.py::{test_adapters_exist,
test_matrix_agreement}`. Both files shell out to external adapter binaries
(`asn1-cross-impl/adapters/go_asn1.exe`, `utf8-cross-impl/adapters/{rust,go,simdutf}_utf8.exe`)
that are absent on this host. They import nothing this mission added and do not touch any
changed file, so they are pre-existing environment failures, not regressions; 419 collected =
the 395 tests recorded in the operation context plus the 24 added here.

---

## 11. Limitations and threats to validity

1. **§4.2 is protocol-conditional.** No result here is a conformance violation. A library that
   sorts length-first is implementing the §4.2.3 alternative, which the RFC defines as equally
   normative. The defect being repaired is in *Frontier's label*, not in the libraries.
2. **ciborium's canonical mode is driver-side and is not §4.2.3 in general.** ciborium 0.2.2
   exposes `CanonicalValue` (an `Ord` wrapper) and `cmp_value` is private; it has no canonical
   *encoder*. The driver sorts every map's entries with `CanonicalValue` and then serialises.
   The result measures "ciborium's own comparator applied canonically", and that comparator
   deviates from §4.2.3 for keys in `[-256, -129]` (§8.4). A different driver could sort
   differently, and the crate itself could be fixed.
3. **cbor2 canonical is a compiled extension.** Behaviour was measured, not read from source
   (the installed wheel ships `_cbor2.cp311-win_amd64.pyd` with no Python encoder). The
   measured result is unambiguous; *why* upstream chose length-first is not established here —
   cbor2's own documentation was not fetched, and the only lineage statement available in this
   repository is the adapter's paraphrase, which is Frontier's text, not cbor2's.
4. **cbor-x was measured with one non-default option.** `useTag259ForMaps:false` prevents the
   explicit-map tag wrapper; with the module-level default the output gains a `d9 01 03`
   prefix, which is unrelated to ordering but makes byte comparison meaningless. Both forms
   are recorded. cbor-x has no canonical mode under any option set consulted.
5. **Coverage bounds the claim.** 18 vectors cannot prove universal behaviour, and this is not
   hypothetical here: the corpus as first delivered could not see ciborium's `[-256, -129]`
   defect, and the claim drawn from it had to be narrowed once a vector covered that window.
   The supported claims are corpus-scoped plus the specific boundary probes cited in §8.4.
6. **The insertion-order probe uses reversal.** A hypothetical encoder sorting by a third key
   would be invariant but match neither rule; it is classified `NEITHER`, correctly, but the
   probe cannot distinguish "sorts by something else" from "deterministic for another reason".
7. **API expressiveness limits cbor2 coverage.** 3 of 12 discriminating vectors are
   `NOT_EXPRESSIBLE` for cbor2 because its map entry point is a Python `dict`. Those cells are
   unmeasured, not passing.
8. **Duplicate-key decoding** was observed, not adjudicated: §5.6 explicitly lets a generic
   decoder reject, pass all entries, or lose entries, provided it documents which. cbor2 and
   cbor-x lose the first entry; ciborium's `Value::Map` retains both. No documentation check
   was performed.
9. **Single host, single run.** Windows 10.0.26100, one machine, one version of each library.
   Cross-version and cross-platform behaviour is untested.
10. **The well-formedness observations are single-vector probes.** `f8 14`–`f8 17` were tested
    as bare items and inside a one-pair map; no fuzzing or systematic sweep of the
    additional-information space was performed, and no upstream issue search was done.

---

## 12. Unresolved questions

1. Does any widely used implementation implement §4.2.1 bytewise ordering? None of the three
   measured here does in its canonical mode. `fxamacker/cbor`, `cborg`, `cbor-java` and
   `tinycbor` were not tested.
2. Is cbor2's length-first canonical sort a documented choice or an inherited RFC 7049
   default that upstream would consider changeable? The repository's cbor2 adapter docstring
   says cbor2's docs cite "RFC 7049 §3.9 (and the updated RFC 8949 §4.2)" — that is Frontier's
   paraphrase, not a cbor2 statement, and cbor2's own documentation was not fetched. The
   installed wheel carries no readable encoder source.
3. Are the `f8 14`–`f8 17` acceptances in cbor-x and ciborium intentional, tested behaviour or
   an unchecked path? Upstream issue search was not performed; the observation is unadjudicated.
4. Do other comparators have windows like ciborium's? One window is now known and bounded
   (`[-256, -129]`, root-caused to `Integer::canonical_len`). Whether ciborium has further
   deviations for keys the corpus does not exercise (large negative integers beyond `-32768`,
   floats, tags, arrays-as-keys) was not swept; nor was cbor2's compiled comparator probed
   beyond the boundaries listed in §8.4. The reviewer's text-23/24-byte hypothesis was tested
   and is a non-issue: encoded length is content length plus head width, and head width is
   non-decreasing in length.
5. Whether the committed vector files should be regenerated in place or superseded by the new
   corpus is an integration decision for the orchestrator; this mission deliberately left them
   untouched.

---

## 13. Reproduction instructions

```powershell
$wt = "C:\Users\Dhane\frontier-execution\2026-11-25\wt\cbor"
$ev = "C:\Users\Dhane\frontier-execution\2026-11-25\evidence\cbor"
$py = "C:\Users\Dhane\frontier\.venv\Scripts\python.exe"
$env:PYTHONDONTWRITEBYTECODE = "1"
$env:PYTHONPATH = "$wt\src"

# 1. corpus self-check, no libraries needed
cd "$wt\cbor-cross-impl\ordering"; & $py -B ordering_corpus.py
& $py -B audit_committed_vectors.py "$ev\committed_vector_audit.json" --cbor2

# 2. tests
cd $wt; & $py -B -m pytest tests\test_cbor_ordering_oracle.py -q -p no:cacheprovider

# 3. rebuild the two disposable drivers if needed
cd "$ev\libdrivers\cborx"; npm install cbor-x --no-audit --no-fund
cd "$ev\libdrivers\ciborium"; cargo build --release

# 4. full matrix
cd "$wt\cbor-cross-impl\ordering"
& $py -B run_ordering_matrix.py --out "$ev\ordering_matrix.json" `
    --drivers "$ev\libdrivers" --ciborium-version 0.2.2
```

Expected: `CORPUS VALID`, 26 tests passing, and the attribution table in §8.1 reproduced
exactly (including ciborium canonical reading `MIXED`).

---

## 14. Recommended next action

1. **Integrate the corrected instrument, not the stale vectors.** Point the experiment at
   `cbor-cross-impl/ordering/` (or regenerate `vectors/*.jsonl` with `encode_item_with_rule`)
   and relabel the result. The defensible replacement claim is:

   > cbor2 6.1.4's canonical mode implements RFC 8949 §4.2.3 on every measured discriminating
   > vector and at every integer and text boundary probed. ciborium 0.2.2's driver-side
   > `CanonicalValue` sort matches §4.2.3 on the measured corpus but emits the §4.2.1 order for
   > negative keys in `[-256, -129]`, so it is a §4.2.3 approximation, not an implementation.
   > cbor-x 1.6.9 has no canonical mode. The historical three-lineage "canonical agreement" is
   > therefore one §4.2.3 implementation (cbor2), one approximation with a known defect
   > (ciborium), and one library that makes no canonical claim (cbor-x).

   It is **not** supported to say "ciborium implements §4.2.3" without the `[-256, -129]`
   caveat, and it is not supported to say the agreement is evidence about §4.2.1.
2. **Retire the 111-vector canonical column.** 108/111 vectors cannot discriminate and the
   other 3 are recorded with the wrong rule's bytes. Any future claim drawn from that matrix
   should cite the new corpus instead.
3. **Separate mission for the `f8 14`–`f8 17` acceptance.** Two of three decoders accept a
   not-well-formed encoding of `false`/`true`/`null`/`undefined`. That needs its own reproducer,
   an upstream check, and an independent review before it is called anything stronger than an
   observation.
4. **Independent review** of `rfc8949_ordering.py` by a non-synthesizer role, with one
   requirement: re-derive the two RFC example orders from the RFC text without reading the
   corpus, and confirm the minimal pair.
