Vendored upstream OMA reduction sources (`reductions/<X>.R<n>.lean`).

Fetched with `python math-firehose/fetch_oma_targets.py reductions <X>.R<n>`
from HuggingFace (`Left-To-Solve/open-problems`, `Left-To-Solve/lean-proofs`)
or GitHub raw with backoff, cached on the firehose scratch disk. Staged into
the `OMAReductions` library (`R_<san>.lean`) by `math-firehose/stage_oma.py`.
Submission files for a step import the matching `OMAReductions.R_<san>` module.
