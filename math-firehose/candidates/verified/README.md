# Verified Phase 10 candidates

Only submissions that are **Step-0-clean** (not in `/api/solved`, no open PR,
still `sorry` in formal-conjectures) **and CI-green** on
`.github/workflows/math-firehose.yml` (`#oma_guard` prints `OMA guard: ok`, and
`#print axioms` stays within `propext`, `Classical.choice`, `Quot.sound`) are
staged here. A green build alone is not promotion: nothing here is submitted
upstream without the human's explicit sign-off.

Each winner is a triple:

| file | content |
|---|---|
| `<id>.lean` | the exact-format submission (`theorem OMA.solution : type_of% @<id>` / reduction `main` / `OMA.disproof`) |
| `<id>.lean.meta.json` | the sidecar metadata used by `verify_candidate.py` |
| `<id>.ci.json` | `{run_url, run_id, commit, verified_at, statement_fidelity}` evidence record |

No file is placed here by hand: `ci_loop.py` (or the human) copies it from a
downloaded CI artifact after the shard's `result.json` says `pass`.
