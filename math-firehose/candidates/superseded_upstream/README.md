# Superseded upstream candidates (regression fixtures)

These files are **NOT for PR submission**. They are preserved as working
regression fixtures: both submissions were CI-green and `#oma_guard`-verified
in Phase 11, but were disqualified because the truncated 1,000-PR cache missed
open upstream PRs for the same targets.

| file | target | disposition |
|------|--------|-------------|
| `mse-4781908.lean` | mse-4781908 | superseded upstream (open PR existed) |
| `Green14.W_3_18.R2.H1.R1.lean` | Green14.W_3_18.R2.H1.R1 | superseded upstream (parent `Green14.W_3_18.R2.H1` PR #308393) |
| `Green14.W_3_18.R2.H1.R1.lean.meta.json` | metadata for the above | provenance only |
| `Green14.W_3_18.R2.H1.R1.r6b.result.json` / `.r6b.log` | CI r6b run result | provenance only |

Rescued from `R:\firehose\phase11\batch4\` and
`R:\firehose\phase11\run-r6b\` on 2026-12-20; SHA-256 verified on copy.
