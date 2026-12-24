# Mathlib PR facts — Aztec Diamond (`Q4832965`)

Collected 2026-12-24 via `gh api`.

- `Q4832965` in mathlib4 `docs/1000.yaml`: `title: Aztec diamond theorem` only (no decl/decls/url).
- PR search `Aztec type:pr`: 0 open PRs. No domino-tiling/Aztec API in Mathlib (statement is self-contained finite combinatorics).
- References for the shuffling proof: Elkies–Kuperberg–Larsen–Propp (1992); Propp, "Domino shuffling" (§2 local parity argument); Kuo condensation (2004, alternative).
- Our Python brute-force check (n ≤ 3) is in `R:\firehose\aztec_check2.py` this session; key convention fix: good blocks in `AD_{n−1}` use `isWhite n` parity (same as bad blocks), verified exhaustively.
