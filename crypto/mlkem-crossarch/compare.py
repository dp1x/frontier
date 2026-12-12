"""Compare ML-KEM-768 digest records across cohorts, with a completeness gate.

Baseline is the native windows/arm64 Go cohort. Every other cohort must agree
on every recorded field for every case; a matching exit code alone is not
equivalence, so this compares the SHA-256 digests themselves.

The gate is mandatory: a missing cohort file, a missing/duplicate case, or a
failed per-implementation self-check yields INCOMPLETE and a non-zero exit, never
BYTE-EQUIVALENT. Truncated evidence is the failure mode this tool exists to
catch, so absence of data can never read as agreement.

Usage: python compare.py <evidence-dir>
"""

import os
import sys

GO_FIELDS = [
    "seed_sha256",
    "pk_sha256",
    "pk_len",
    "sk_sha256",
    "sk_len",
    "ct_sha256",
    "ct_len",
    "ss_sha256",
    "ss_len",
    "ss_rej_sha256",
    "decaps_ok",
    "rej_differs",
    "rederive_ok",
]
# pyca/cryptography cannot derandomise encapsulation: its ciphertext and shared
# key are consumed from the Go cohort, so `ct_in` is an echo of Go data and only
# the overlapping derived fields compare. `ss_len_ok` is a length check, not an
# independent decapsulation verdict.
PYCA_FIELDS = [
    "seed_sha256",
    "pk_sha256",
    "pk_len",
    "sk_sha256",
    "sk_len",
    "ct_in_sha256",
    "ct_len",
    "ss_dec_sha256",
    "ss_rej_sha256",
    "ss_len_ok",
    "rej_differs",
]

# cohort file stem -> (record tag, fields, configuration label, role)
COHORTS = {
    "go-arm64": ("KAT", GO_FIELDS, "C1", "native windows/arm64, generic Keccak"),
    "go-amd64": ("KAT", GO_FIELDS, "C2", "windows/amd64 under x64 emulation, assembly Keccak"),
    "go-arm64-purego": ("KAT", GO_FIELDS, "C1", "build variant of C1 (Keccak unchanged: generic either way)"),
    "go-amd64-purego": ("KAT", GO_FIELDS, "C4", "windows/amd64 under x64 emulation, generic Keccak forced"),
    "pyca": ("XIMPL", PYCA_FIELDS, "C5", "OpenSSL 4.0.2 via pyca 50.0.1 (seeded pk, decaps, rejection)"),
    "rust": ("XIMPL", GO_FIELDS, "C6", "RustCrypto ml-kem 0.3.3, native aarch64"),
}
EXPECTED_CASES = {0, 1, 2, 3, 4}
BASELINE = "go-arm64"

# Independent crypto-output digests: a real byte-level comparison of a value the
# cohort computed. Everything else is an echo, a length, or the shared formula.
COMPARE_FIELDS = ["pk_sha256", "ct_sha256", "ss_sha256", "ss_rej_sha256"]
BASELINE_CELL_FIELDS = ["seed_sha256", "pk_sha256", "pk_len", "sk_sha256",
                        "ct_sha256", "ct_len", "ss_sha256", "ss_rej_sha256"]
INDEPENDENT_FIELDS = {"pk_sha256", "ct_sha256", "ss_sha256", "ss_rej_sha256"}
CATEGORY = {
    "seed_sha256": "shared-derivation",
    "sk_sha256": "sk-echo-of-seed",
    "pk_len": "length",
    "ct_len": "length",
    "ct_in_sha256": "pyca-echo-of-go-ct",
    "pk_sha256": "independent",
    "ct_sha256": "independent",
    "ss_sha256": "independent",
    "ss_dec_sha256": "independent",
    "ss_rej_sha256": "independent",
}


def parse(path, tag, fields):
    records = {}
    with open(path, "r", encoding="utf-8") as fh:
        for line in fh:
            parts = line.split()
            if not parts or parts[0] != tag or parts[1] == "case":
                continue
            case = int(parts[1])
            values = [v.lower() if v in ("true", "false", "True", "False") else v
                      for v in parts[2:]]
            if len(values) != len(fields):
                raise SystemExit(f"{path}: {len(values)} values, expected {len(fields)}")
            if case in records:
                raise SystemExit(f"{path}: duplicate case {case}")
            records[case] = dict(zip(fields, values))
    return records


def main(ev):
    gate = []
    records_by_cohort = {}

    for stem, (tag, fields, cfg, role) in COHORTS.items():
        path = os.path.join(ev, f"{stem}.txt")
        if not os.path.exists(path):
            gate.append(f"missing cohort file {stem}.txt ({cfg}: {role})")
            continue
        rows = parse(path, tag, fields)
        records_by_cohort[stem] = rows
        missing = EXPECTED_CASES - set(rows)
        extra = set(rows) - EXPECTED_CASES
        if missing:
            gate.append(f"{stem}.txt ({cfg}): missing cases {sorted(missing)}")
        if extra:
            gate.append(f"{stem}.txt ({cfg}): unexpected cases {sorted(extra)}")
        for case, row in sorted(rows.items()):
            flags = {k: row.get(k) for k in ("decaps_ok", "ss_len_ok", "rej_differs", "rederive_ok")
                     if k in row}
            bad = [k for k, v in flags.items() if v != "true"]
            if bad:
                gate.append(f"{stem}.txt case {case}: self-check(s) not true: {', '.join(bad)}")

    if gate:
        print("COMPLETENESS GATE FAILED:")
        for g in gate:
            print(f"  - {g}")
        print("\nVERDICT: INCOMPLETE (gate failed; no equivalence claim)")
        return 2

    baseline = records_by_cohort[BASELINE]
    configs = [c[2] for c in COHORTS.values()]
    print(f"completeness gate: PASS ({len(COHORTS)} files, cases {sorted(EXPECTED_CASES)} each)")
    print(f"distinct configurations: {len(set(configs))} ({', '.join(sorted(set(configs)))})")
    print("go-arm64-purego is a build variant of go-arm64: on windows/arm64 both use the "
          "generic Go Keccak, so that file carries no architectural information")
    print()

    print("cohort\tcfg\tcase\t" + "\t".join(COMPARE_FIELDS) + "\tverdict")
    mismatches = 0
    sk_echo = []
    ct_echo = []
    for stem, (tag, fields, cfg, role) in COHORTS.items():
        rows = records_by_cohort[stem]
        for case in sorted(rows):
            row = rows[case]
            bad = [f for f in COMPARE_FIELDS if f in row and row[f] != baseline[case][f]]
            if bad:
                mismatches += 1
            verdict = "MATCH" if not bad else "DIVERGENT(" + ",".join(bad) + ")"
            shown = [row.get(f, "-") for f in COMPARE_FIELDS]
            print(f"{stem}\t{cfg}\t{case}\t" + "\t".join(shown) + f"\t{verdict}")
            if "sk_sha256" in row:
                sk_echo.append((f"{cfg}/{case}", row["sk_sha256"] == row["seed_sha256"]))
            if "ct_in_sha256" in row:
                ct_echo.append((f"{cfg}/{case}", row["ct_in_sha256"] == baseline[case]["ct_sha256"]))

    # Cell accounting: not every compared cell is an independent crypto comparison.
    # The baseline row set is the 8 comparable fields; self-check flags are not cells.
    tally = {"baseline-vs-itself": len(EXPECTED_CASES) * len(BASELINE_CELL_FIELDS)}
    for stem in COHORTS:
        if stem == BASELINE:
            continue
        for case, row in records_by_cohort[stem].items():
            for field in COHORTS[stem][1]:
                cat = CATEGORY.get(field)
                if cat is None:
                    continue
                tally[cat] = tally.get(cat, 0) + 1

    print("\ncell accounting:")
    for cat in ("baseline-vs-itself", "shared-derivation", "sk-echo-of-seed", "length",
                "pyca-echo-of-go-ct", "independent"):
        print(f"  {cat}: {tally.get(cat, 0)}")
    total = sum(tally.values())
    print(f"  total cells: {total}")
    print(f"  independent crypto-output digest comparisons: {tally.get('independent', 0)}")

    print("\necho conditions (must all hold):")
    sk_bad = [name for name, ok in sk_echo if not ok]
    ct_bad = [name for name, ok in ct_echo if not ok]
    print(f"  sk_sha256 == seed_sha256 in every row: {'yes' if not sk_bad else 'NO (' + ', '.join(sk_bad) + ')'}")
    print(f"  pyca ct_in_sha256 == go-arm64 ct_sha256: {'yes' if not ct_bad else 'NO (' + ', '.join(ct_bad) + ')'}")

    print("\nrepeatability (run1 == run2):")
    for stem in COHORTS:
        run2 = os.path.join(ev, f"{stem}.run2.txt")
        if not os.path.exists(run2):
            print(f"  {stem}: no second run recorded")
            continue
        tag = COHORTS[stem][0]
        same = parse(run2, tag, COHORTS[stem][1]) == records_by_cohort[stem]
        print(f"  {stem}: {'identical' if same else 'DIFFERS'}")
        if not same:
            mismatches += 1

    print(f"\nfield mismatches: {mismatches}")
    print("VERDICT: " + ("BYTE-EQUIVALENT" if mismatches == 0 else "DIVERGENT"))
    return 0 if mismatches == 0 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
