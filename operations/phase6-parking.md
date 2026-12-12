# Phase 6 parking notes

Recorded 2026-12-12 in the Phase 6 integration worktree
(`operations/worktrees/phase6-closure`, branch `integ/2026-12-phase6`).
Disposition only: no YAML mission status was changed.

- `msn-2026-0025` (QUIC overlong frame-type handling) - PARKED. No QUIC parser
  core is available in this environment, so the experiment cannot run here.
  YAML status remains `pending`.
- `msn-2026-0002` (cross-path invariance of ML-KEM encapsulation-key checks) -
  PARKED. Blocked by missing evidence; YAML status remains
  `blocked-by-missing-evidence`.
- `rsh-2026-0001` .. `rsh-2026-0004` - RETURNED, awaiting review. The external
  research outputs are untrusted input and changed no finding. Triage is in
  `_phase6/subagents/C-hpke-x509-rsh.md`.

The same notes were appended to `STATUS.md` and `missions/INDEX.md` in the
worktree for visibility. Those two files are full copies of the canonical
untracked dashboards; they are deliberately NOT committed because a tracked
copy would collide with the canonical untracked copy at integration.
