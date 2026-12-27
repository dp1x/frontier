import Solution.HoffmanWielandt.Frobenius

/-!
# Hoffman–Wielandt inequality

Conjugate the difference `A - B` by unitary matrices so that
`Uᴴ * (A - B) * V = diagonal lam * W - W * diagonal mu`, where `W = Uᴴ * V`.
The squared-modulus matrix `S i j = ‖W i j‖^2` is doubly stochastic, so by
Birkhoff's theorem it is a convex combination of permutation matrices. Choosing
a permutation minimizing the matched eigenvalue distance finishes the proof.
-/

namespace HoffmanWielandt

open Matrix

variable {n : ℕ}

/-- **Hoffman–Wielandt inequality** for complex matrices given unitary diagonalizations. -/
theorem hoffman_wielandt
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (lam mu : Fin n → ℂ)
    (hA : A = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal lam *
      Matrix.conjTranspose (U : Matrix (Fin n) (Fin n) ℂ))
    (hB : B = (V : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal mu *
      Matrix.conjTranspose (V : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ σ : Equiv.Perm (Fin n),
      ∑ i : Fin n, ‖lam i - mu (σ i)‖ ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, ‖A i j - B i j‖ ^ 2 := by
  classical
  let Uc : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ)
  let Vc : Matrix (Fin n) (Fin n) ℂ := (V : Matrix (Fin n) (Fin n) ℂ)
  let H : Matrix (Fin n) (Fin n) ℂ := Matrix.conjTranspose Uc
  have hUleft : H * Uc = 1 := by
    have := Matrix.UnitaryGroup.star_mul_self U
    simpa [H, Uc, Matrix.star_eq_conjTranspose] using this
  have hUright : Uc * H = 1 := by
    have := U.2.2
    simpa [H, Uc, Matrix.star_eq_conjTranspose] using this
  have hVleft : Matrix.conjTranspose Vc * Vc = 1 := by
    have := Matrix.UnitaryGroup.star_mul_self V
    simpa [Vc, Matrix.star_eq_conjTranspose] using this
  have hVright : Vc * Matrix.conjTranspose Vc = 1 := by
    have := V.2.2
    simpa [Vc, Matrix.star_eq_conjTranspose] using this
  let W : Matrix (Fin n) (Fin n) ℂ := H * Vc
  have hWleft : Matrix.conjTranspose W * W = 1 := by
    calc Matrix.conjTranspose W * W
        = (Matrix.conjTranspose Vc * Matrix.conjTranspose H) * (H * Vc) := by
            rw [show W = H * Vc from rfl, Matrix.conjTranspose_mul]
      _ = Matrix.conjTranspose Vc * ((Matrix.conjTranspose H * H) * Vc) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            have hH : Matrix.conjTranspose H * H = 1 := by
              simpa [H, Matrix.conjTranspose_conjTranspose] using hUright
            rw [hH, Matrix.one_mul, hVleft]
  have hWright : W * Matrix.conjTranspose W = 1 := by
    calc W * Matrix.conjTranspose W
        = (H * Vc) * (Matrix.conjTranspose Vc * Matrix.conjTranspose H) := by
            rw [show W = H * Vc from rfl, Matrix.conjTranspose_mul]
      _ = H * ((Vc * Matrix.conjTranspose Vc) * Matrix.conjTranspose H) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [hVright, Matrix.one_mul]
            have hH : H * Matrix.conjTranspose H = 1 := by
              simpa [H, Matrix.conjTranspose_conjTranspose] using hUleft
            exact hH
  have hconj : H * (A - B) * Vc =
      Matrix.diagonal lam * W - W * Matrix.diagonal mu := by
    have hA' : H * A * Vc = Matrix.diagonal lam * W := by
      rw [hA]
      calc H * (Uc * Matrix.diagonal lam * Matrix.conjTranspose Uc) * Vc
          = (H * Uc) * Matrix.diagonal lam * (Matrix.conjTranspose Uc * Vc) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal lam * W := by
              rw [hUleft, Matrix.one_mul]
    have hB' : H * B * Vc = W * Matrix.diagonal mu := by
      rw [hB]
      calc H * (Vc * Matrix.diagonal mu * Matrix.conjTranspose Vc) * Vc
          = (H * Vc) * Matrix.diagonal mu * (Matrix.conjTranspose Vc * Vc) := by
              simp only [Matrix.mul_assoc]
          _ = W * Matrix.diagonal mu := by
              rw [hVleft, Matrix.mul_one]
    calc H * (A - B) * Vc
        = (H * A - H * B) * Vc := by rw [Matrix.mul_sub]
      _ = H * A * Vc - H * B * Vc := by rw [Matrix.sub_mul]
      _ = Matrix.diagonal lam * W - W * Matrix.diagonal mu := by rw [hA', hB']
  have hfrob : frobSq (A - B) = frobSq (Matrix.diagonal lam * W - W * Matrix.diagonal mu) := by
    have hHleft : H.conjTranspose * H = 1 := by
      simpa [H, Matrix.conjTranspose_conjTranspose] using hUright
    rw [← frobSq_mul_left (L := H) hHleft, ← frobSq_mul_right (R := Vc) hVright, hconj]
  have hentry : frobSq (Matrix.diagonal lam * W - W * Matrix.diagonal mu) =
      ∑ i : Fin n, ∑ j : Fin n, ‖lam i - mu j‖ ^ 2 * ‖W i j‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have h : (Matrix.diagonal lam * W - W * Matrix.diagonal mu) i j =
        (lam i - mu j) * W i j := by
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm,
        mul_assoc]
      ring
    rw [h, norm_mul, mul_pow]
  let S : Matrix (Fin n) (Fin n) ℝ := fun i j => ‖W i j‖ ^ 2
  let Lfun : Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun M => ∑ i : Fin n, ∑ j : Fin n, ‖lam i - mu j‖ ^ 2 * M i j
  have hfrobS : frobSq (A - B) = Lfun S := by
    rw [hfrob]
    exact hentry
  have hS : S ∈ doublyStochastic ℝ (Fin n) :=
    mem_doublyStochastic_of_unitary hWleft hWright
  obtain ⟨w, hw0, hw1, hwS⟩ :=
    exists_eq_sum_perm_of_mem_doublyStochastic (R := ℝ) hS
  have hperm_apply : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n),
      (σ.permMatrix ℝ) i j = if j = σ i then 1 else 0 := by
    intro σ i j
    classical
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  let E : Equiv.Perm (Fin n) → ℝ :=
    fun σ => ∑ i : Fin n, ‖lam i - mu (σ i)‖ ^ 2
  have hLfun_perm : ∀ σ : Equiv.Perm (Fin n), Lfun (σ.permMatrix ℝ) = E σ := by
    intro σ
    simp only [Lfun, E]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (σ i)]
    · rw [hperm_apply σ i (σ i)]
      simp
    · intro j _ hji
      rw [hperm_apply σ i j]
      have hne : j ≠ σ i := hji
      simp [hne]
    · intro h
      simp at h
  have hL_add : ∀ M N : Matrix (Fin n) (Fin n) ℝ, Lfun (M + N) = Lfun M + Lfun N := by
    intro M N
    simp only [Lfun, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have hL_smul : ∀ (a : ℝ) (M : Matrix (Fin n) (Fin n) ℝ), Lfun (a • M) = a * Lfun M := by
    intro a M
    simp only [Lfun, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hL_sum : Lfun (∑ σ : Equiv.Perm (Fin n), w σ • σ.permMatrix ℝ) =
      ∑ σ : Equiv.Perm (Fin n), w σ * E σ := by
    have hgen : ∀ s : Finset (Equiv.Perm (Fin n)),
        Lfun (∑ σ ∈ s, w σ • σ.permMatrix ℝ) = ∑ σ ∈ s, w σ * E σ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Lfun]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hL_add, hL_smul, hLfun_perm a, ih]
    simpa using hgen Finset.univ
  have hLS : Lfun S = ∑ σ : Equiv.Perm (Fin n), w σ * E σ := by
    rw [← hwS, hL_sum]
  haveI : Nonempty (Equiv.Perm (Fin n)) := ⟨Equiv.refl _⟩
  obtain ⟨σ₀, -, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ : Equiv.Perm (Fin n) => ∑ i : Fin n, ‖lam i - mu (σ i)‖ ^ 2)
    Finset.univ_nonempty
  have hminE : ∀ σ : Equiv.Perm (Fin n), E σ₀ ≤ E σ := by
    intro σ
    exact hmin σ (Finset.mem_univ σ)
  have hE0_le : E σ₀ ≤ Lfun S := by
    rw [hLS]
    calc E σ₀ = ∑ σ : Equiv.Perm (Fin n), w σ * E σ₀ := by
          rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ σ : Equiv.Perm (Fin n), w σ * E σ :=
          Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (hminE σ) (hw0 σ))
  refine ⟨σ₀, ?_⟩
  have hfinal : E σ₀ ≤ frobSq (A - B) := by
    rw [hfrobS]
    exact hE0_le
  simpa [E, frobSq, Matrix.sub_apply] using hfinal

end HoffmanWielandt
