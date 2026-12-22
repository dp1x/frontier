import Solution.Frobenius.Basic

namespace Frobenius

open Polynomial

variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]

/-- F01: the real dimension of a finite-dimensional division algebra is positive. -/
theorem finrank_pos : 0 < Module.finrank ℝ D := Module.finrank_pos

/-- F04/F07 engine: every element of a finite-dimensional real division algebra has
degree at most two over `ℝ`. Indeed `ℝ[a] ≅ AdjoinRoot (minpoly ℝ a)` is a finite
algebraic extension of `ℝ`, hence (as `ℂ` is algebraically closed of degree 2) at most
two-dimensional. -/
theorem minpoly_natDegree_le_two (a : D) : (minpoly ℝ a).natDegree ≤ 2 := by
  have hInt : IsIntegral ℝ a := Algebra.IsIntegral.isIntegral a
  have hm : (minpoly ℝ a).Monic := minpoly.monic hInt
  have hIrr : Irreducible (minpoly ℝ a) := minpoly.irreducible hInt
  haveI : Fact (Irreducible (minpoly ℝ a)) := ⟨hIrr⟩
  have hfin : Module.finrank ℝ (AdjoinRoot (minpoly ℝ a)) = (minpoly ℝ a).natDegree := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℝ) hm.ne_zero)]
    rfl
  have halg : Algebra.IsAlgebraic ℝ (AdjoinRoot (minpoly ℝ a)) :=
    Algebra.IsAlgebraic.of_finite ℝ _
  rcases IsAlgClosed.nonempty_algEquiv_or_of_finrank_eq_two (F := ℝ) (F' := ℂ)
      (E := AdjoinRoot (minpoly ℝ a)) Complex.finrank_real_complex with h | h
  · have h1 : Module.finrank ℝ (AdjoinRoot (minpoly ℝ a)) = 1 := by
      have := h.some.toLinearEquiv.finrank_eq
      rwa [Module.finrank_self] at this
    omega
  · have h2 : Module.finrank ℝ (AdjoinRoot (minpoly ℝ a)) = 2 := by
      have := h.some.toLinearEquiv.finrank_eq
      rwa [Complex.finrank_real_complex] at this
    omega

/-- F07: every element is either a real scalar or satisfies an irreducible quadratic
relation `a² = p a - q` with negative discriminant. -/
theorem real_or_quadratic (a : D) :
    (∃ t : ℝ, a = algebraMap ℝ D t) ∨
      ∃ p q : ℝ, p ^ 2 < 4 * q ∧ a * a = p • a - algebraMap ℝ D q := by
  have hInt : IsIntegral ℝ a := Algebra.IsIntegral.isIntegral a
  have hm : (minpoly ℝ a).Monic := minpoly.monic hInt
  have hIrr : Irreducible (minpoly ℝ a) := minpoly.irreducible hInt
  haveI : Fact (Irreducible (minpoly ℝ a)) := ⟨hIrr⟩
  have hfin : Module.finrank ℝ (AdjoinRoot (minpoly ℝ a)) = (minpoly ℝ a).natDegree := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℝ) hm.ne_zero)]
    rfl
  have halg : Algebra.IsAlgebraic ℝ (AdjoinRoot (minpoly ℝ a)) :=
    Algebra.IsAlgebraic.of_finite ℝ _
  have hpos : 0 < (minpoly ℝ a).natDegree := minpoly.natDegree_pos hInt
  rcases IsAlgClosed.nonempty_algEquiv_or_of_finrank_eq_two (F := ℝ) (F' := ℂ)
      (E := AdjoinRoot (minpoly ℝ a)) Complex.finrank_real_complex with h | h
  · -- `AdjoinRoot (minpoly ℝ a) ≅ ℝ`, so `a` is a real scalar
    left
    have h1 : Module.finrank ℝ (AdjoinRoot (minpoly ℝ a)) = 1 := by
      have := h.some.toLinearEquiv.finrank_eq
      rwa [Module.finrank_self] at this
    have hdeg : (minpoly ℝ a).natDegree = 1 := by omega
    have hm1 : minpoly ℝ a = X + C ((minpoly ℝ a).coeff 0) := by
      have := Polynomial.eq_X_add_C_of_natDegree_le_one (p := minpoly ℝ a) (by omega)
      rwa [hm.leadingCoeff] at this
    refine ⟨-((minpoly ℝ a).coeff 0), ?_⟩
    have haev : Polynomial.aeval a (minpoly ℝ a) = 0 := minpoly.aeval ℝ a
    rw [hm1] at haev
    simpa using haev
  · -- `AdjoinRoot (minpoly ℝ a) ≅ ℂ`
    right
    let z : ℂ := h.some (AdjoinRoot.root (minpoly ℝ a))
    let x : ℝ := z.re
    let y : ℝ := z.im
    let J : AdjoinRoot (minpoly ℝ a) := h.some.symm Complex.I
    have hJ : J * J = -1 := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hh := congrArg h.some.symm hI
      simpa [J, map_mul] using hh
    let lift : AdjoinRoot (minpoly ℝ a) →ₐ[ℝ] D :=
      AdjoinRoot.liftAlgHom (minpoly ℝ a) (Algebra.ofId ℝ D) a (by
        rw [Polynomial.eval₂_algebraMap]
        exact minpoly.aeval ℝ a)
    have hroot : lift (AdjoinRoot.root (minpoly ℝ a)) = a :=
      AdjoinRoot.liftAlgHom_root (minpoly ℝ a) (Algebra.ofId ℝ D) a _
    let u : D := lift J
    have hu : u * u = -1 := by
      have hh := map_mul lift J J
      rw [hJ] at hh
      simpa [u] using hh.symm
    have hxy : AdjoinRoot.root (minpoly ℝ a) = algebraMap ℝ _ x + algebraMap ℝ _ y * J := by
      apply h.some.injective
      simp only [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.apply_symm_apply]
      exact Complex.re_add_im z
    have ha' : a = algebraMap ℝ D x + algebraMap ℝ D y * u := by
      have hh := congrArg lift hxy
      simp only [map_add, map_mul, AlgHom.commutes, hroot, u] at hh
      exact hh.symm
    have hy : y ≠ 0 := by
      rintro rfl
      have hareal : a = algebraMap ℝ D x := by simpa using ha'
      have := minpoly.eq_X_sub_C_of_algebraMap (A := D) x
      rw [haeq] at this
      sorry
    have hdisc : (2 * x) ^ 2 < 4 * (x ^ 2 + y ^ 2) := by
      nlinarith [sq_pos_of_ne_zero hy]
    refine ⟨2 * x, x ^ 2 + y ^ 2, hdisc, ?_⟩
    rw [Algebra.smul_def]
    have hsub : a - algebraMap ℝ D x = algebraMap ℝ D y * u := by
      rw [ha']
      abel
    have hsquare : (a - algebraMap ℝ D x) * (a - algebraMap ℝ D x) =
        -algebraMap ℝ D (y * y) := by
      rw [hsub]
      calc
        (algebraMap ℝ D y * u) * (algebraMap ℝ D y * u)
            = algebraMap ℝ D y * (u * algebraMap ℝ D y) * u := by noncomm_ring
        _ = algebraMap ℝ D y * (algebraMap ℝ D y * u) * u := by
              rw [← Algebra.commutes y u]
        _ = (algebraMap ℝ D y * algebraMap ℝ D y) * (u * u) := by noncomm_ring
        _ = algebraMap ℝ D (y * y) * (-1) := by rw [hu, ← map_mul]
        _ = -algebraMap ℝ D (y * y) := by rw [mul_neg, mul_one]
    calc
      a * a
          = (a - algebraMap ℝ D x) * (a - algebraMap ℝ D x) + algebraMap ℝ D x * a +
              a * algebraMap ℝ D x - algebraMap ℝ D x * algebraMap ℝ D x := by
            noncomm_ring
      _ = -algebraMap ℝ D (y * y) + algebraMap ℝ D x * a + algebraMap ℝ D x * a -
              algebraMap ℝ D (x * x) := by
            rw [hsquare, Algebra.commutes x a, ← map_mul]
      _ = algebraMap ℝ D (2 * x) * a - algebraMap ℝ D (x ^ 2 + y ^ 2) := by
            rw [← add_mul, ← map_add, ← map_add]
            congr 1
            ring

end Frobenius
