import Mathlib

/-!
# Can every orientation preserving homeomorphism of a manifold isotoped to be identity on a locally flat embedded disk?

Source: https://mathoverflow.net/questions/478910
Credit: @arihantbansal

The question asks whether each orientation-preserving homeomorphism of a connected,
oriented topological manifold without boundary is isotopic to one fixing a locally
flat oriented disk pointwise. Relative integer singular homology is the homology of
the cokernel of the inclusion on singular chain complexes, built with
`AlgebraicTopology.singularChainComplexFunctor`. An orientation is a family of local
homology generators induced locally by a common relative class. A homeomorphism
preserves orientation if its induced maps carry these generators to the chosen
generators at the image points. An isotopy is a level-preserving homeomorphism of
the cylinder. The disk is the closed unit ball embedded by restriction of an open
embedding of Euclidean space that carries an orientation to the chosen orientation.
-/

namespace OMA.S_mo_478910

open CategoryTheory CategoryTheory.Limits

noncomputable section

private abbrev singularChains : TopCat.{0} ⥤ ChainComplex AddCommGrpCat.{0} ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)

private abbrev subspaceInclusion {X : Type} [TopologicalSpace X] (A : Set X) :
    TopCat.of A ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The integer singular chain complex of a pair. -/
def relSingularChainComplex (X : Type) [TopologicalSpace X] (A : Set X) :
    ChainComplex AddCommGrpCat.{0} ℕ :=
  cokernel (singularChains.map (subspaceInclusion A))

/-- The degree-`m` integer singular homology of a pair. -/
def relSingularHomology (m : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) :
    AddCommGrpCat.{0} :=
  (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) m).obj
    (relSingularChainComplex X A)

/-- The induced map on integer singular homology of pairs. -/
def relSingularHomologyMap (m : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : ∀ x ∈ A, f x ∈ B) :
    relSingularHomology m X A ⟶ relSingularHomology m Y B := by
  let fAB : TopCat.of A ⟶ TopCat.of B :=
    TopCat.ofHom
      ⟨fun a => ⟨f a, hf a a.property⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcomm : subspaceInclusion A ≫ TopCat.ofHom f = fAB ≫ subspaceInclusion B :=
    TopCat.ext fun _ => rfl
  unfold relSingularHomology relSingularChainComplex
  apply (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) m).map
  exact cokernel.desc (singularChains.map (subspaceInclusion A))
    (singularChains.map (TopCat.ofHom f) ≫ cokernel.π (singularChains.map (subspaceInclusion B)))
    (by
      rw [← Category.assoc, ← Functor.map_comp, hcomm, Functor.map_comp, Category.assoc,
        cokernel.condition, comp_zero])

/-- An orientation given by locally consistent generators of the local homology groups. -/
structure ManifoldOrientation (m : ℕ) (M : Type) [TopologicalSpace M] where
  localClass : (x : M) → relSingularHomology m M ({x}ᶜ)
  isGenerator : ∀ x : M, AddSubgroup.zmultiples (localClass x) = ⊤
  locallyConsistent : ∀ x : M,
    ∃ (U : Set M) (_ : IsOpen U) (_ : x ∈ U) (μU : relSingularHomology m M Uᶜ),
      ∀ y (hy : y ∈ U),
        relSingularHomologyMap m (A := Uᶜ) (B := {y}ᶜ) (ContinuousMap.id M)
            (fun z hz hzy => hz ((show z = y from hzy).symm ▸ hy)) μU =
          localClass y

/-- A homeomorphism is orientation-preserving if it preserves the chosen local classes. -/
def IsOrientationPreserving (m : ℕ) {M : Type} [TopologicalSpace M]
    (μ : ManifoldOrientation m M) (f : M ≃ₜ M) : Prop :=
  ∀ x : M,
    relSingularHomologyMap m (A := {x}ᶜ) (B := {f x}ᶜ) (f : C(M, M))
        (fun _ hz hfz => hz (f.injective hfz)) (μ.localClass x) = μ.localClass (f x)

/-- An isotopy is given by a level-preserving homeomorphism of the cylinder. -/
def IsIsotopic {M : Type} [TopologicalSpace M] (f F : M ≃ₜ M) : Prop :=
  ∃ H : (unitInterval × M) ≃ₜ (unitInterval × M),
    (∀ t x, (H (t, x)).1 = t) ∧ (∀ x, (H (0, x)).2 = f x) ∧ (∀ x, (H (1, x)).2 = F x)

/-- The disk embedding extends to an open embedding carrying an orientation to `μ`. -/
def IsLocallyFlatOrientedDiskEmbedding (m : ℕ) {M : Type} [TopologicalSpace M]
    (μ : ManifoldOrientation m M)
    (Φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) : Prop :=
  ∃ (μR : ManifoldOrientation m (EuclideanSpace ℝ (Fin m))) (Φext : EuclideanSpace ℝ (Fin m) → M)
    (hΦext : Topology.IsOpenEmbedding Φext),
      (∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, Φext x = Φ x) ∧
      ∀ x : EuclideanSpace ℝ (Fin m),
        relSingularHomologyMap m (A := {x}ᶜ) (B := {Φext x}ᶜ) ⟨Φext, hΦext.continuous⟩
            (fun _ hz hzx => hz (hΦext.injective hzx)) (μR.localClass x) = μ.localClass (Φext x)

theorem main :
    ∀ (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ConnectedSpace M]
      (μ : ManifoldOrientation m M) (f : M ≃ₜ M),
      IsOrientationPreserving m μ f →
      ∃ (Φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) (F : M ≃ₜ M),
        IsLocallyFlatOrientedDiskEmbedding m μ Φ ∧
        IsOrientationPreserving m μ F ∧
        IsIsotopic f F ∧
        ∀ x, F (Φ x) = Φ x := by
  sorry

end

end OMA.S_mo_478910