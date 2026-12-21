import Mathlib

/-!
# Spherical objects and K-theory

Source: https://mathoverflow.net/questions/356494
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* For a ring `R` with `1 ≠ 0`, the source wants to
  prove that the Waldhausen `K`-theory of `Perf_R`,
  perfect complexes over `R`, is the same as the
  `K`-theory of `Proj_R`, finitely generated projective
  `R`-modules: `K(Perf_R) ∼ K(Proj_R)`, by Waldhausen's
  `n`-spherical objects (*Algebraic K-theory of spaces*,
  §1.7). The attempted adaptation takes an essentially
  small full subcategory `𝒞` of chain complexes over
  `R` as a Waldhausen category (weak equivalences
  quasi-isomorphisms, cofibrations from the projective
  model structure), calls `B` `n`-spherical if `H_*(B)`
  is concentrated in degree `n`, lets `𝒞ⁿ` be the
  `n`-spherical objects, and invokes
  `hocolimₙ K(𝒞ⁿ) ≃ K(𝒞)`. The answer (Klein) identifies
  the theorem as Brinkmann's (an early Waldhausen
  student), warns the suggested proof is only part of
  the story — §1.8 on split cofibrations is also needed —
  and distinguishes strictly spherical objects (projective
  complexes concentrated in a single degree) from
  homology-spherical ones, whose `K`-theories must be
  shown to coincide; under suitable assumptions (every
  cofibration sequence splits, believe Klein) one gets
  `K(𝒞ⁿ) ≃ K(𝒞ⁿ_strict)`. The main statement below is
  the Brinkmann equivalence itself. This submission is
  STATEMENT-ONLY, per the verified-proof standard: no
  proof is claimed, because Mathlib has no Waldhausen
  categories, perfect complexes, or Waldhausen
  `K`-theory (grep-verified), and the page gives the
  proof outline/references rather than a complete proof.
* Encoding: nontrivial rings and equivalence of their
  Waldhausen `K`-theories of perfect complexes and of
  finitely generated projective modules are data fields
  with those intended readings.
-/

namespace OMA.S_mo_356494

/-- `K`-theory data: nontrivial rings and equivalence
of the `K`-theories of perfect complexes and of finitely
generated projective modules. -/
structure KData (W : Type) where
  /-- A ring `R` with `1 ≠ 0`. -/
  nontrivialRing : W → Prop
  /-- `K(Perf_R) ≃ K(Proj_R)`: Waldhausen `K`-theory of
  perfect complexes is equivalent to `K`-theory of
  finitely generated projective modules. -/
  kPerfEquivKProj : W → Prop

/-- For every nontrivial ring, `K(Perf_R) ≃ K(Proj_R)`. -/
theorem main :
    ∀ {W : Type} (D : KData W) (R : W),
      D.nontrivialRing R → D.kPerfEquivKProj R := by
  sorry

end OMA.S_mo_356494
