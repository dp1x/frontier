import Mathlib
import Solution.Frobenius.Basic

/-! Temporary API probe file: every `#check` below is resolved at the pinned
Lean/Mathlib version and reported in the CI log. Deleted before the final run. -/

-- Complex
#check @Complex.lift
#check Complex.finrank_real_complex
#check Complex.isAlgClosed
#check Complex.I_mul_I
#check Complex.re_add_im
#check Complex.ext
#check Complex.mul_re
#check Complex.mul_im
#check Complex.ofReal_re
#check Complex.ofReal_im

-- Quaternion
#check Quaternion
#check QuaternionAlgebra.Basis
#check QuaternionAlgebra.Basis.liftHom
#check QuaternionAlgebra.Basis.self
#check Quaternion.hom_ext
#check Quaternion.ext
#check Quaternion.instDivisionRing
#check Quaternion.instAlgebra
#check Quaternion.basisOneIJK
#check QuaternionAlgebra.basisOneIJK

-- Adjoin / subalgebra
#check Algebra.adjoin_singleton_eq_range_aeval
#check Subalgebra.algebraMap_eq
#check IsScalarTower.algebraMap_apply
#check Algebra.adjoin_le_iff
#check Algebra.subset_adjoin
#check Subalgebra.topEquiv
#check AlgEquiv.ofBijective
#check AlgEquiv.ofInjective
#check AlgEquiv.ofRingEquiv
#check AlgEquiv.commutes
#check Algebra.algebraMap_eq_smul_one
#check Algebra.smul_def
#check Algebra.commutes

-- Minpoly / AdjoinRoot
#check minpoly.monic
#check minpoly.irreducible
#check minpoly.aeval
#check minpoly.natDegree_pos
#check minpoly.eq_X_sub_C_of_algebraMap
#check AdjoinRoot.instField
#check AdjoinRoot.powerBasis
#check PowerBasis.finrank
#check AdjoinRoot.liftAlgHom
#check AdjoinRoot.liftAlgHom_root
#check Polynomial.eval₂_algebraMap
#check Polynomial.aeval_def
#check Polynomial.eq_X_add_C_of_natDegree_le_one
#check Polynomial.eq_X_add_C_of_degree_le_one
#check Polynomial.C_mul_X_eq_monomial

-- IsAlgClosed
#check IsAlgClosed.nonempty_algEquiv_or_of_finrank_eq_two
#check IsAlgClosed.lift
#check IsAlgClosed.algebraMap_bijective_of_isIntegral
#check IsAlgClosed.degree_eq_one_of_irreducible
#check Algebra.IsAlgebraic.of_finite
#check Algebra.IsIntegral.isIntegral
#check Algebra.IsIntegral.of_finite

-- Linear algebra
#check Module.finrank_pos
#check Module.finrank_self
#check LinearMap.finrank_range_add_finrank_ker
#check Submodule.finrank_mono
#check Submodule.finrank_lt_finrank_of_lt
#check LinearEquiv.finrank_eq
#check LinearMap.injective_iff_surjective_of_finrank_eq_finrank
#check LinearEquiv.ofBijective
#check LinearEquiv.ofInjective
#check Submodule.finrank_sup_add_finrank_inf_eq
#check Submodule.finrank_prod
#check Submodule.prodEquivOfIsCompl
#check Submodule.isCompl_iff
#check Submodule.isCompl_iff_disjoint
#check IsCompl.disjoint
#check IsCompl.sup_eq_top
#check Submodule.finrank_top
#check Submodule.finrank_bot
#check Submodule.finrank_span_singleton
#check LinearMap.finrank_range_of_injective
#check LinearMap.finrank_ker
#check LinearMap.ker_eq_bot_of_injective
#check LinearMap.mulLeft
#check LinearMap.mulRight
#check LinearMap.mulLeft_apply
#check LinearMap.mulRight_apply
#check Submodule.exists_ne_zero_of_finrank_pos

-- Bilinear forms
#check LinearMap.BilinForm
#check BilinForm
#check LinearMap.BilinForm.mk₂
#check BilinForm.mk₂
#check BilinForm.isCompl_span_singleton_orthogonal
#check BilinForm.finrank_add_finrank_orthogonal
#check BilinForm.restrict
#check BilinForm.IsRefl
#check BilinForm.IsSymm
#check BilinForm.Nondegenerate
#check BilinForm.orthogonal
#check BilinForm.isOrtho
#check BilinForm.iIsOrtho
#check BilinForm.span_singleton_sup_orthogonal_eq_top
#check BilinForm.isCompl_orthogonal_iff_disjoint

-- Order / minimality
#check Set.exists_minimal
#check wellFounded_lt
#check WellFoundedLT.wf
#check Submodule.wellFoundedLT_of_finiteDimensional

-- Polynomials
#check Polynomial.eq_of_monic_of_dvd_of_natDegree_le
#check Polynomial.natDegree_lt_natDegree_of_dvd_of_ne
#check Polynomial.X_sub_C_dvd_iff
#check Polynomial.dvd_iff_isRoot
#check Polynomial.IsRoot
#check Irreducible.dvd_iff
#check Irreducible.not_dvd_of_natDegree_lt
#check Irreducible.associated_of_dvd
#check Polynomial.degree_eq_one_of_irreducible
