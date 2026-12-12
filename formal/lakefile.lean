import Lake
open Lake DSL

package «frontier_formal»

@[default_target]
lean_lib «Formal»

-- Mathlib v4.22.0 resolves to commit 79e94a093aff4a60fb1b1f92d9681e407124c2ca.
-- Pin the commit rather than the movable tag; no lake-manifest.json is committed.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "79e94a093aff4a60fb1b1f92d9681e407124c2ca"
