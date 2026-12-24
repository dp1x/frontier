# Mathlib PR facts — Artin–Zorn (`Q2558669`)

Collected 2026-12-24 via `gh api` / `curl` (no web search tool).

- `Q2558669` in `leanprover-community/mathlib4` `docs/1000.yaml`: `title: Artin–Zorn theorem` only (no decl/decls/url).
- `Mathlib/RingTheory/LittleWedderburn.lean` TODO (verbatim): "When alternativity is added to Mathlib, one could formalise the Artin-Zorn theorem, which states that any finite alternative division ring is in fact a field."
- `littleWedderburn` (instance): `(D : Type*) [DivisionRing D] [Finite D] : Field D`, module `Mathlib.RingTheory.LittleWedderburn`; alias `Finite.divisionRing_to_field`.
- Code search `IsAlternative` in mathlib4: 0 hits (no alternative-ring API exists yet).
- PR search `Artin Zorn in:title type:pr`: 0 open PRs.
- `NonAssocRing` defined in `Mathlib/Algebra/Ring/Defs.lean`; provides `MulZeroClass`, so `[NoZeroDivisors A]` typechecks (CI smoke test pending).
