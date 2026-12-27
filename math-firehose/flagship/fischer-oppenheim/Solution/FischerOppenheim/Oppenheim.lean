import Solution.FischerOppenheim.DetBlock

open scoped Matrix Classical ComplexOrder MatrixOrder
open Matrix

namespace FischerOppenheim

lemma oppenheim_posSemidef {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A.det).re * ∏ i : Fin n, (B i i).re ≤ ((A.hadamard B).det).re := by
  classical
  induction n with
  | zero =>
      simp
  | succ n ih =>
      let A' : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ :=
        A.submatrix finSumFinEquiv finSumFinEquiv
      let B' : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ :=
        B.submatrix finSumFinEquiv finSumFinEquiv
      have hA' : A'.PosSemidef := hA.submatrix finSumFinEquiv
      have hB' : B'.PosSemidef := hB.submatrix finSumFinEquiv
      let A₀ : Matrix (Fin n) (Fin n) ℂ := A'.toBlocks₁₁
      let a : Matrix (Fin n) (Fin 1) ℂ := A'.toBlocks₁₂
      let α : Matrix (Fin 1) (Fin 1) ℂ := A'.toBlocks₂₂
      have h21A : A'.toBlocks₂₁ = aᴴ := by
        ext i j
        simp only [a, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.conjTranspose_apply]
        exact (hA'.1.apply (Sum.inr i) (Sum.inl j)).symm
      have hArep : A' = Matrix.fromBlocks A₀ a aᴴ α := by
        have h := Matrix.fromBlocks_toBlocks A'
        rw [h21A] at h
        exact h.symm
      let B₀ : Matrix (Fin n) (Fin n) ℂ := B'.toBlocks₁₁
      let b : Matrix (Fin n) (Fin 1) ℂ := B'.toBlocks₁₂
      let β : Matrix (Fin 1) (Fin 1) ℂ := B'.toBlocks₂₂
      have h21B : B'.toBlocks₂₁ = bᴴ := by
        ext i j
        simp only [b, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.conjTranspose_apply]
        exact (hB'.1.apply (Sum.inr i) (Sum.inl j)).symm
      have hBrep : B' = Matrix.fromBlocks B₀ b bᴴ β := by
        have h := Matrix.fromBlocks_toBlocks B'
        rw [h21B] at h
        exact h.symm
      have hA₀_eq : A'.submatrix (Sum.inl : Fin n → Fin n ⊕ Fin 1)
          (Sum.inl : Fin n → Fin n ⊕ Fin 1) = A₀ := by
        ext i j
        simp [A₀, Matrix.toBlocks₁₁, Matrix.submatrix_apply]
      have hB₀_eq : B'.submatrix (Sum.inl : Fin n → Fin n ⊕ Fin 1)
          (Sum.inl : Fin n → Fin n ⊕ Fin 1) = B₀ := by
        ext i j
        simp [B₀, Matrix.toBlocks₁₁, Matrix.submatrix_apply]
      have hβ_eq : B'.submatrix (Sum.inr : Fin 1 → Fin n ⊕ Fin 1)
          (Sum.inr : Fin 1 → Fin n ⊕ Fin 1) = β := by
        ext i j
        simp [β, Matrix.toBlocks₂₂, Matrix.submatrix_apply]
      have hA₀ : A₀.PosSemidef := by
        have h := hA'.submatrix (Sum.inl : Fin n → Fin n ⊕ Fin 1)
        rwa [hA₀_eq] at h
      have hB₀ : B₀.PosSemidef := by
        have h := hB'.submatrix (Sum.inl : Fin n → Fin n ⊕ Fin 1)
        rwa [hB₀_eq] at h
      have hAhadBdet : (A.hadamard B).det = (A'.hadamard B').det := by
        have hsub : (A.hadamard B).submatrix finSumFinEquiv finSumFinEquiv =
            A'.hadamard B' := by
          ext i j
          simp [A', B', Matrix.hadamard, Matrix.submatrix_apply]
        rw [← hsub]
        exact (Matrix.det_submatrix_equiv_self finSumFinEquiv (A.hadamard B)).symm
      by_cases hAdet : A'.det = 0
      · have hAorig : A.det = 0 := by
          have h : A'.det = A.det := by
            simp [A']
          exact h.symm.trans hAdet
        rw [hAorig]
        simp only [Complex.zero_re, zero_mul]
        rw [hAhadBdet]
        exact (psd_det_real_nonneg (psd_hadamard hA' hB')).2
      · have hA'pd : A'.PosDef := hA'.posDef_iff_det_ne_zero.mpr hAdet
        have hA₀pd : A₀.PosDef := by
          have h := hA'pd.submatrix (Sum.inl_injective (α := Fin n) (β := Fin 1))
          rwa [hA₀_eq] at h
        have hA₀det : A₀.det ≠ 0 := (hA₀.posDef_iff_det_ne_zero).mp hA₀pd
        have hA₀unit : IsUnit A₀.det := isUnit_iff_ne_zero.mpr hA₀det
        have hA₀unitM : IsUnit A₀ := (Matrix.isUnit_iff_isUnit_det A₀).mpr hA₀unit
        obtain ⟨instA₀⟩ := hA₀unitM.nonempty_invertible
        let : Invertible A₀ := instA₀
        let S : Matrix (Fin 1) (Fin 1) ℂ := α - aᴴ * A₀⁻¹ * a
        have hS : S.PosSemidef := by
          have hiff := Matrix.PosDef.fromBlocks₁₁ (A := A₀) a α hA₀pd
          have hAblock : (Matrix.fromBlocks A₀ a aᴴ α).PosSemidef := by
            rw [← hArep]
            exact hA'
          exact hiff.mp hAblock
        let A₁' : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ :=
          Matrix.fromBlocks A₀ a aᴴ (aᴴ * A₀⁻¹ * a)
        have hA₁' : A₁'.PosSemidef := by
          have hiff := Matrix.PosDef.fromBlocks₁₁ (A := A₀) a
            (aᴴ * A₀⁻¹ * a) hA₀pd
          apply hiff.mpr
          have hz : (aᴴ * A₀⁻¹ * a) - aᴴ * A₀⁻¹ * a = 0 := sub_self _
          rw [hz]
          exact PosSemidef.zero
        have hSdet_real := psd_det_real_nonneg hS
        have hSdet_eq : S.det = S 0 0 := Matrix.det_fin_one S
        have hS00_im : (S 0 0).im = 0 := by simpa [hSdet_eq] using hSdet_real.1
        have hS00_nonneg : 0 ≤ (S 0 0).re := by simpa [hSdet_eq] using hSdet_real.2
        have hβpsd : β.PosSemidef := by
          have h := hB'.submatrix (Sum.inr : Fin 1 → Fin n ⊕ Fin 1)
          rwa [hβ_eq] at h
        have hβ := psd_det_real_nonneg hβpsd
        have hβeq : β.det = β 0 0 := Matrix.det_fin_one β
        have hβim : (β 0 0).im = 0 := by simpa [hβeq] using hβ.1
        have hβnonneg : 0 ≤ (β 0 0).re := by simpa [hβeq] using hβ.2
        let A₂' : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ :=
          Matrix.fromBlocks 0 0 0 S
        have hAdecomp : A' = A₁' + A₂' := by
          rw [hArep]
          dsimp only [A₁', A₂', S]
          rw [Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp
          · simp
          · simp
          · abel
        have hAdet_re : (A'.det).re = (A₀.det).re * (S 0 0).re := by
          have hblockdet : A'.det = A₀.det * S.det := by
            rw [hArep, Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv]
          have hSreal := psd_det_real_nonneg hS
          have hA0real := psd_det_real_nonneg hA₀
          have hdetre : A'.det.re = A₀.det.re * S.det.re := by
            rw [hblockdet, Complex.mul_re, hA0real.1, hSreal.1]
            ring
          rw [hdetre, hSdet_eq]
        have hAdet_orig : (A'.det).re = (A.det).re := by
          have h : A'.det = A.det := by
            simp [A']
          rw [h]
        have hA2had : A₂'.hadamard B' =
            Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ)
              (0 : Matrix (Fin n) (Fin 1) ℂ)
              (0 : Matrix (Fin 1) (Fin n) ℂ) (S.hadamard β) := by
          dsimp only [A₂']
          rw [hBrep, fromBlocks_hadamard]
          simp
        let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
          (A₁'.hadamard B').submatrix finSumFinEquiv.symm finSumFinEquiv.symm
        let c : ℂ := S 0 0 * β 0 0
        have hNdet : N.det = (A₁'.hadamard B').det := by
          simp [N]
        have hNapply : ∀ i j : Fin n,
            N (Fin.castSucc i) (Fin.castSucc j) = A₀ i j * B₀ i j := by
          intro i j
          change (A₁'.hadamard B') (finSumFinEquiv.symm (Fin.castSucc i))
              (finSumFinEquiv.symm (Fin.castSucc j)) = A₀ i j * B₀ i j
          rw [finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_apply_castSucc,
            Matrix.hadamard_apply]
          have h1 : A₁' (Sum.inl i) (Sum.inl j) = A₀ i j := by
            simp [A₁']
          have h2 : B' (Sum.inl i) (Sum.inl j) = B₀ i j := by
            simp [B', B₀, Matrix.toBlocks₁₁, Matrix.submatrix_apply]
          rw [h1, h2]
        have hminor : N.submatrix Fin.castSucc Fin.castSucc =
            A₀.hadamard B₀ := by
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.hadamard_apply]
          exact hNapply i j
        have hA2sub : (A₂'.hadamard B').submatrix finSumFinEquiv.symm
            finSumFinEquiv.symm =
            (fun i j : Fin (n + 1) =>
              if i = Fin.last n ∧ j = Fin.last n then c else 0) := by
          rw [hA2had]
          ext i j
          cases i using Fin.lastCases with
          | cast i =>
              have hi : Fin.castSucc i ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
              cases j using Fin.lastCases with
              | cast j => simp [Matrix.submatrix_apply, hi]
              | last => simp [Matrix.submatrix_apply, hi]
          | last =>
              cases j using Fin.lastCases with
              | cast j =>
                  have hj : Fin.castSucc j ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
                  simp [Matrix.submatrix_apply, hj]
              | last => simp [Matrix.submatrix_apply, Matrix.hadamard_apply, c]
        have hsingle : N + Matrix.of (fun i j : Fin (n + 1) =>
              if i = Fin.last n ∧ j = Fin.last n then c else 0) =
            N.updateRow (Fin.last n)
              (N (Fin.last n) + Pi.single (Fin.last n) c) := by
          ext i j
          rw [Matrix.add_apply, Matrix.updateRow_apply]
          by_cases hi : i = Fin.last n
          · by_cases hj : j = Fin.last n
            · simp [hi, hj, Pi.single_eq_same]
            · have hne : j ≠ Fin.last n := hj
              simp [hi, hj, Pi.single_eq_of_ne hne]
          · simp [hi]
        have hMform : (A'.hadamard B').submatrix finSumFinEquiv.symm
            finSumFinEquiv.symm =
            N.updateRow (Fin.last n)
              (N (Fin.last n) + Pi.single (Fin.last n) c) := by
          have hdist : A'.hadamard B' =
              A₁'.hadamard B' + A₂'.hadamard B' := by
            rw [hAdecomp, add_hadamard_left]
          rw [hdist, Matrix.submatrix_add]
          change N + (A₂'.hadamard B').submatrix finSumFinEquiv.symm
              finSumFinEquiv.symm = _
          rw [hA2sub]
          exact hsingle
        have hdetblock := det_add_last_entry N c
        have hdet_eq_complex : (A.hadamard B).det =
            (A₁'.hadamard B').det + c * (A₀.hadamard B₀).det := by
          rw [hAhadBdet]
          have hdetA' : (A'.hadamard B').det =
              ((A'.hadamard B').submatrix finSumFinEquiv.symm
                finSumFinEquiv.symm).det :=
            (Matrix.det_submatrix_equiv_self finSumFinEquiv.symm
              (A'.hadamard B')).symm
          rw [hdetA', hMform, hdetblock, hminor, hNdet]
        have hA1had_psd : (A₁'.hadamard B').PosSemidef := psd_hadamard hA₁' hB'
        have hA1det_nonneg : 0 ≤ (A₁'.hadamard B').det.re :=
          (psd_det_real_nonneg hA1had_psd).2
        have hA0had_psd : (A₀.hadamard B₀).PosSemidef := psd_hadamard hA₀ hB₀
        have hA0had_real := psd_det_real_nonneg hA0had_psd
        have hIH := ih A₀ B₀ hA₀ hB₀
        have hprodB : (∏ i : Fin (n + 1), (B i i).re) =
            (∏ i : Fin n, (B₀ i i).re) * (β 0 0).re := by
          have h1 := finSumFinEquiv.prod_comp (fun i : Fin (n + 1) => (B i i).re)
          have h2 : (∏ i : Fin n ⊕ Fin 1, (B (finSumFinEquiv i) (finSumFinEquiv i)).re) =
              (∏ i : Fin n, (B₀ i i).re) * (β 0 0).re := by
            rw [Fintype.prod_sum_type]
            congr 1
            simp [β, B', Matrix.toBlocks₂₂, Matrix.submatrix_apply,
              finSumFinEquiv_apply_right]
          rw [h2] at h1
          exact h1.symm
        have hdet_real_eq : (A.hadamard B).det.re =
            (A₁'.hadamard B').det.re +
              (S 0 0).re * (β 0 0).re * (A₀.hadamard B₀).det.re := by
          rw [hdet_eq_complex]
          have hc_re : c.re = (S 0 0).re * (β 0 0).re := by
            dsimp only [c]
            rw [Complex.mul_re, hS00_im, hβim]
            ring
          have hc_im : c.im = 0 := by
            dsimp only [c]
            rw [Complex.mul_im, hS00_im, hβim]
            ring
          rw [Complex.add_re, Complex.mul_re, hc_re, hc_im, hA0had_real.1]
          ring
        calc (A.det).re * ∏ i : Fin (n + 1), (B i i).re
            = (A₀.det).re * (S 0 0).re *
                ((∏ i : Fin n, (B₀ i i).re) * (β 0 0).re) := by
                rw [hprodB, ← hAdet_orig, hAdet_re]
          _ = ((A₀.det).re * ∏ i : Fin n, (B₀ i i).re) *
                ((S 0 0).re * (β 0 0).re) := by ring
          _ ≤ ((A₀.hadamard B₀).det).re * ((S 0 0).re * (β 0 0).re) := by
                exact mul_le_mul_of_nonneg_right hIH
                  (mul_nonneg hS00_nonneg hβnonneg)
          _ ≤ (A₁'.hadamard B').det.re +
                (S 0 0).re * (β 0 0).re * (A₀.hadamard B₀).det.re := by
                have hcomm : ((A₀.hadamard B₀).det).re *
                    ((S 0 0).re * (β 0 0).re) =
                    (S 0 0).re * (β 0 0).re *
                      ((A₀.hadamard B₀).det).re := by ring
                rw [hcomm]
                linarith
          _ = (A.hadamard B).det.re := hdet_real_eq.symm

end FischerOppenheim
