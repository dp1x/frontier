import Mathlib

/-!
# Betti numbers of smooth models of homeomorphic singular varieties

Source: https://mathoverflow.net/questions/402428
Credit: @sturdy4days

Two integral projective varieties over ℂ have the same function field up to
ℂ-isomorphism exactly when they are birational over ℂ. We use this criterion
to specify the two function fields in the question. The complex points carry
the analytic topology, obtained by testing openness on each affine open chart.
Betti numbers are the ranks of the singular homology groups over ℚ.
-/

namespace OMA.S_mo_402428

open AlgebraicGeometry CategoryTheory

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d5e8e9dd6e9dc422738ab483053f51ea866b372/statements/mo-266863.lean#L57-L59 (via LTS Wiki)
noncomputable def complexProjectiveSpace (r : ℕ) : Scheme.{0} := by
  letI := MvPolynomial.gradedAlgebra (σ := Fin (r + 1)) (R := ℂ)
  exact Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d5e8e9dd6e9dc422738ab483053f51ea866b372/statements/mo-266863.lean#L62-L72 (via LTS Wiki)
noncomputable def complexProjectiveSpaceMap (r : ℕ) :
    complexProjectiveSpace r ⟶ Spec (CommRingCat.of ℂ) := by
  letI := MvPolynomial.gradedAlgebra (σ := Fin (r + 1)) (R := ℂ)
  let A := MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ
  let c : ℂ →+* A 0 :=
    { toFun := fun a => ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b) }
  exact Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom c)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d5e8e9dd6e9dc422738ab483053f51ea866b372/statements/mo-266863.lean#L75-L77 (via LTS Wiki)
def ProjectiveOverComplex {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∃ (r : ℕ) (i : X ⟶ complexProjectiveSpace r),
    IsClosedImmersion i ∧ i ≫ complexProjectiveSpaceMap r = s

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d5e8e9dd6e9dc422738ab483053f51ea866b372/statements/mo-249953.lean#L39-L41 (via LTS Wiki)
noncomputable abbrev analyticAffine (A : Type*) [CommRing A] [Algebra ℂ A] :
    TopologicalSpace (A →ₐ[ℂ] ℂ) :=
  TopologicalSpace.induced (fun p : A →ₐ[ℂ] ℂ => (p : A → ℂ)) inferInstance

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d5e8e9dd6e9dc422738ab483053f51ea866b372/statements/mo-249953.lean#L44-L45 (via LTS Wiki)
def ComplexPoints {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) :=
  {p : Spec (CommRingCat.of ℂ) ⟶ X // p ≫ f = 𝟙 _}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d5e8e9dd6e9dc422738ab483053f51ea866b372/statements/mo-249953.lean#L58-L66 (via LTS Wiki)
noncomputable def chartPoint {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    {A : Type} [CommRing A] [Algebra ℂ A] (j : Spec (CommRingCat.of A) ⟶ X)
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (q : A →ₐ[ℂ] ℂ) : ComplexPoints f :=
  ⟨Spec.map (CommRingCat.ofHom q.toRingHom) ≫ j, by
    rw [Category.assoc, hj, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    simp⟩

/-- The final topology for the affine open charts of the complex variety. -/
noncomputable abbrev analyticTopology {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) :
    TopologicalSpace (ComplexPoints f) :=
  ⨆ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (_ : Algebra.FiniteType ℂ A)
    (j : Spec (CommRingCat.of A) ⟶ X) (_ : IsOpenImmersion j)
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ A))),
    TopologicalSpace.coinduced (chartPoint f j hj) (analyticAffine A)

noncomputable def complexSpace {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) : TopCat :=
  @TopCat.of (ComplexPoints f) (analyticTopology f)

-- Adapted to rational coefficients from LTS Wiki declaration 1207583 (mo-416713).
noncomputable def betti (n : ℕ) (T : TopCat.{0}) : Cardinal :=
  Module.rank ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
    (ModuleCat.of ℚ ℚ)).obj T)

theorem main : ∀ (X Y : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of ℂ))
    (g : Y ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral X] [IsIntegral Y],
    ProjectiveOverComplex f → ProjectiveOverComplex g →
    ¬ Smooth f → ¬ Smooth g → Nonempty (complexSpace f ≃ₜ complexSpace g) →
    ∃ (X' Y' : Scheme.{0}) (f' : X' ⟶ Spec (CommRingCat.of ℂ))
      (g' : Y' ⟶ Spec (CommRingCat.of ℂ)),
      IsIntegral X' ∧ IsIntegral Y' ∧ ProjectiveOverComplex f' ∧ ProjectiveOverComplex g' ∧
      Smooth f' ∧ Smooth g' ∧ Scheme.BirationalOver f f' ∧ Scheme.BirationalOver g g' ∧
      ∀ n : ℕ, betti n (complexSpace f') = betti n (complexSpace g') := by
  sorry

end OMA.S_mo_402428
