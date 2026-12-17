Vendored upstream OMA statement sources (`statements/<id>.lean`).

Fetched with `python math-firehose/fetch_oma_targets.py statements <id>` from
HuggingFace (`Left-To-Solve/open-problems`, `Left-To-Solve/lean-proofs`) or
GitHub raw with backoff, cached on the firehose scratch disk. Staged into the
`OMAStatements` library (`S_<san>.lean`) by `math-firehose/stage_oma.py`.
Only needed for problems the upstream catalogue has no Lean statement for.
