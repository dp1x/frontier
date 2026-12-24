import Mathlib
import Solution.BrauerNesbitt.IdempotentLift

/-!
# Wedderburn–Artin block decomposition and lifted idempotents

For a finite-dimensional `k`-algebra `A`:
1. `A` is Artinian (`isArtinian_of_tower k A A`), so `J := Ring.jacobson A` is nilpotent.
2. `A ⧸ J` is Artinian with zero Jacobson radical, hence semisimple.
3. By Artin–Wedderburn, `A ⧸ J ≃+* ∀ b : Fin numBlocks, Matrix (Fin (d b)) (Fin (d b)) (D b)`.
4. Lift each block central idempotent `π b` to an idempotent `e b : A`.
5. Every simple `A`-module belongs to a unique block `b` (where `e b` acts as `id` and
   `e b'` acts as `0` for `b' ≠ b`), and any two simples in the same block are `A`-linearly
   isomorphic (via `IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule`).
-/

namespace BrauerNesbitt

universe u v

/-- Left multiplication by a nilpotent element `t` makes `1 - t` a left unit. -/
private lemma exists_left_inv_one_sub_of_pow_zero {A : Type*} [Ring A]
    {t : A} {N : ℕ} (ht : t ^ N = 0) : ∃ s : A, s * (1 - t) = 1 := by
  refine ⟨∑ i ∈ Finset.range N, t ^ i, ?_⟩
  have h := geom_sum_mul_neg t N
  simpa [ht] using h

/-- The quotient of an Artinian ring by its Jacobson radical has trivial Jacobson radical. -/
lemma jacobson_quotient_jacobson_eq_bot {A : Type*} [Ring A] [IsArtinianRing A] :
    Ring.jacobson (A ⧸ Ring.jacobson A) = ⊥ := by
  set J := Ring.jacobson A
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson (R := A)
  rw [eq_bot_iff]
  intro qx hqx
  revert hqx
  refine Quotient.inductionOn qx ?_
  intro x hqx
  change Ideal.Quotient.mk J x = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change x ∈ J
  have hJidem : Ideal.jacobson J = J := by
    simpa only [J, Ideal.jacobson_bot] using
      (Ideal.jacobson_idem (I := (⊥ : Ideal A)))
  rw [← hJidem]
  apply Ideal.mem_jacobson_iff.mpr
  intro a
  have hqx' : Ideal.Quotient.mk J x ∈ Ideal.jacobson (⊥ : Ideal (A ⧸ J)) := by
    rw [Ideal.jacobson_bot]
    change (⟦x⟧ : A ⧸ J) ∈ Ring.jacobson (A ⧸ J)
    simpa only [J] using hqx
  obtain ⟨qy, hqy⟩ :=
    Ideal.mem_jacobson_iff.mp hqx' (Ideal.Quotient.mk J a)
  revert hqy
  refine Quotient.inductionOn qy ?_
  intro y hqy
  refine ⟨y, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change (Ideal.Quotient.mk J y) * Ideal.Quotient.mk J a * Ideal.Quotient.mk J x +
      Ideal.Quotient.mk J y - 1 ∈ (⊥ : Ideal (A ⧸ J)) at hqy
  have hqy0 :
      (Ideal.Quotient.mk J y) * Ideal.Quotient.mk J a * Ideal.Quotient.mk J x +
        Ideal.Quotient.mk J y - 1 = 0 := by
    simpa using hqy
  simpa [map_sub, map_add, map_mul] using hqy0

/-- Package of Wedderburn–Artin block data and lifted idempotents for a finite-dim `k`-algebra. -/
structure BlockData (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] where
  numBlocks : ℕ
  d : Fin numBlocks → ℕ
  neZero_d : ∀ b, NeZero (d b)
  D : Fin numBlocks → Type v
  divRing_D : ∀ b, DivisionRing (D b)
  equiv : (A ⧸ Ring.jacobson A) ≃+*
    ∀ b : Fin numBlocks, Matrix (Fin (d b)) (Fin (d b)) (D b)
  idem : Fin numBlocks → A
  idem_mk : ∀ b, equiv (Ideal.Quotient.mk (Ring.jacobson A) (idem b)) =
    Pi.single b 1

attribute [instance] BlockData.neZero_d BlockData.divRing_D

/-- Construct `BlockData k A` from `IsArtinianRing` + Artin–Wedderburn + `lift_idempotent`. -/
noncomputable def mkBlockData (k A : Type*) [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] : BlockData k A := by
  haveI : IsArtinianRing A := isArtinian_of_tower k (inferInstance : IsArtinian k A)
  set J := Ring.jacobson A
  haveI : IsArtinianRing (A ⧸ J) := inferInstance
  haveI : IsSemisimpleRing (A ⧸ J) :=
    (IsArtinian.isSemisimpleModule_iff_jacobson (R := A ⧸ J) (M := A ⧸ J)).mpr
      jacobson_quotient_jacobson_eq_bot
  let hAW := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (A ⧸ J)
  let n : ℕ := Classical.choose hAW
  let hAWn := Classical.choose_spec hAW
  let D := Classical.choose hAWn
  let hAWD := Classical.choose_spec hAWn
  let d := Classical.choose hAWD
  let hAWd := Classical.choose_spec hAWD
  let hD := Classical.choose hAWd
  let hAWh := Classical.choose_spec hAWd
  have hne : ∀ b, NeZero (d b) := hAWh.1
  letI : ∀ b, DivisionRing (D b) := hD
  let e : (A ⧸ J) ≃+* ∀ b : Fin n, Matrix (Fin (d b)) (Fin (d b)) (D b) :=
    hAWh.2.some
  let hNil := IsArtinianRing.isNilpotent_jacobson (R := A)
  let N₀ : ℕ := Classical.choose hNil
  have hN₀ : J ^ N₀ = ⊥ := Classical.choose_spec hNil
  have hN : 0 < N₀ + 1 := Nat.succ_pos N₀
  have hJN : J ^ (N₀ + 1) = ⊥ := by
    apply le_bot_iff.mp
    calc J ^ (N₀ + 1) ≤ J ^ N₀ := Ideal.pow_le_pow_right (Nat.le_succ N₀)
      _ = ⊥ := hN₀
  have hlift : ∀ b : Fin n, ∃ eb : A,
      e (Ideal.Quotient.mk J eb) = Pi.single b 1 := by
    intro b
    let π : ∀ c : Fin n, Matrix (Fin (d c)) (Fin (d c)) (D c) :=
      Pi.single b (1 : Matrix (Fin (d b)) (Fin (d b)) (D b))
    let x : A := (Ideal.Quotient.mk_surjective (e.symm π)).choose
    have hx_mk : Ideal.Quotient.mk J x = e.symm π :=
      (Ideal.Quotient.mk_surjective (e.symm π)).choose_spec
    have hπ_idem :
        π * π = π := by
      ext b' i j
      by_cases hb : b' = b
      · subst hb; simp [π, Pi.single_eq_same]
      · simp [π, Pi.single_eq_of_ne hb]
    have hx_mem : x * x - x ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hx_mk]
      have : e.symm π * e.symm π = e.symm π := by
        rw [← map_mul, hπ_idem]
      rw [this, sub_self]
    have hx_pow : (x * x - x) ^ (N₀ + 1) = 0 := by
      have hm := Ideal.pow_mem_pow hx_mem (N₀ + 1)
      rw [hJN] at hm
      exact hm
    obtain ⟨eb, _, heb_q⟩ := lift_idempotent hN x hx_pow
    refine ⟨eb, ?_⟩
    have hq0 : Ideal.Quotient.mk J (x * x - x) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hx_mem
    change e (Ideal.Quotient.mk J eb) = π
    rw [heb_q (Ideal.Quotient.mk J) hq0, hx_mk, e.apply_symm_apply]
  choose eb heb using hlift
  exact
    { numBlocks := n
      d := d
      neZero_d := hne
      D := D
      divRing_D := hD
      equiv := e
      idem := eb
      idem_mk := heb }

/-- The Jacobson radical annihilates every simple `A`-module (by Nakayama). -/
lemma jacobson_smul_eq_zero {A : Type*} [Ring A] [IsArtinianRing A]
    {S : Type*} [AddCommGroup S] [Module A S] [IsSimpleModule A S]
    {j : A} (hj : j ∈ Ring.jacobson A) (s : S) : j • s = 0 := by
  have hle : Ring.jacobson A ≤ Module.annihilator A S :=
    IsSemisimpleModule.jacobson_le_annihilator A S
  exact Module.mem_annihilator.mp (hle hj) s

/-- Action of `a : A` on a simple `A`-module depends only on `e (mk a)`. -/
lemma smul_eq_of_mk_eq {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (bd : BlockData k A)
    {S : Type*} [AddCommGroup S] [Module A S] [IsSimpleModule A S]
    {a₁ a₂ : A}
    (h : bd.equiv (Ideal.Quotient.mk (Ring.jacobson A) a₁) =
         bd.equiv (Ideal.Quotient.mk (Ring.jacobson A) a₂)) (s : S) :
    a₁ • s = a₂ • s := by
  haveI : IsArtinianRing A := isArtinian_of_tower k (inferInstance : IsArtinian k A)
  have hq : Ideal.Quotient.mk (Ring.jacobson A) (a₁ - a₂) = 0 := by
    apply bd.equiv.injective
    simp [map_sub, h]
  have hmem : a₁ - a₂ ∈ Ring.jacobson A := Ideal.Quotient.eq_zero_iff_mem.mp hq
  have hz : (a₁ - a₂) • s = 0 := jacobson_smul_eq_zero hmem s
  rw [sub_smul] at hz
  exact sub_eq_zero.mp hz

/-- Every simple `A`-module has a unique block `b` where `bd.idem b` acts as `id`
    and `bd.idem b'` acts as `0` for `b' ≠ b`. -/
lemma exists_unique_block {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (bd : BlockData k A)
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    ∃! b : Fin bd.numBlocks,
      (∀ s : S, bd.idem b • s = s) ∧
      (∀ b' : Fin bd.numBlocks, b' ≠ b → ∀ s : S, bd.idem b' • s = 0) := by
  letI : Nontrivial S := IsSimpleModule.nontrivial A S
  have hsum_eq : ∑ b : Fin bd.numBlocks, bd.equiv (Ideal.Quotient.mk _ (bd.idem b)) = 1 := by
    ext b i j
    simp only [Finset.sum_apply, bd.idem_mk]
    rw [Finset.sum_eq_single b]
    · simp [Pi.single_eq_same]
    · intro c hc hcb
      simp [Pi.single_eq_of_ne (Ne.symm hcb)]
    · simp
  have hsum_smul : ∀ s : S, (∑ b : Fin bd.numBlocks, bd.idem b) • s = s := by
    intro s
    have := smul_eq_of_mk_eq bd (S := S) (a₁ := ∑ b, bd.idem b) (a₂ := 1)
      (by simpa [map_sum, map_one] using hsum_eq) s
    simpa using this
  have hex_ne : ∃ b : Fin bd.numBlocks, ∃ s : S, bd.idem b • s ≠ 0 := by
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    by_contra hall
    push_neg at hall
    have : s = 0 := by
      rw [← hsum_smul s, Finset.sum_smul]
      exact Finset.sum_eq_zero fun b _ => hall b s
    exact hs this
  obtain ⟨b, s₀, hs₀⟩ := hex_ne
  have hcomm : ∀ c : Fin bd.numBlocks, ∀ a : A, ∀ s : S,
      bd.idem c • (a • s) = a • (bd.idem c • s) := by
    intro c a s
    rw [← mul_smul, ← mul_smul]
    refine smul_eq_of_mk_eq bd ?_ s
    ext b' i j
    simp only [map_mul, bd.idem_mk, Pi.mul_apply]
    by_cases h : b' = c
    · subst h; simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne h]
  have hfix : ∀ s : S, bd.idem b • s = s := by
    let U : Submodule A S :=
      { carrier := {s : S | bd.idem b • s = s}
        add_mem' := by
          intro x y hx hy
          change bd.idem b • (x + y) = x + y
          rw [smul_add, hx, hy]
        zero_mem' := by
          change bd.idem b • (0 : S) = 0
          simp
        smul_mem' := fun a s hs => by
          change bd.idem b • (a • s) = a • s
          rw [hcomm, hs] }
    have hne : U ≠ ⊥ := by
      intro hbot
      have hmem : bd.idem b • s₀ ∈ U := by
        change bd.idem b • (bd.idem b • s₀) = bd.idem b • s₀
        rw [← mul_smul]
        refine smul_eq_of_mk_eq bd ?_ s₀
        ext b' i j
        simp only [map_mul, bd.idem_mk, Pi.mul_apply]
        by_cases h : b' = b
        · subst h; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne h]
      have hmem_bot : bd.idem b • s₀ ∈ (⊥ : Submodule A S) := hbot ▸ hmem
      exact hs₀ hmem_bot
    have htop : U = ⊤ := (eq_bot_or_eq_top U).resolve_left hne
    intro s
    have hs : s ∈ U := htop ▸ trivial
    exact hs
  have horth : ∀ b' : Fin bd.numBlocks, b' ≠ b → ∀ s : S, bd.idem b' • s = 0 := by
    intro b' hne s
    rw [← hfix s, ← mul_smul]
    have := smul_eq_of_mk_eq bd (S := S) (a₁ := bd.idem b' * bd.idem b) (a₂ := 0) (by
      ext b'' i j
      simp only [map_mul, map_zero, bd.idem_mk, Pi.mul_apply, Pi.zero_apply]
      by_cases h1 : b'' = b'
      · subst h1; simp [Pi.single_eq_of_ne hne]
      · simp [Pi.single_eq_of_ne h1]) s
    simpa using this
  refine ⟨b, ⟨hfix, horth⟩, ?_⟩
  intro b' ⟨hfix', _⟩
  by_contra hne
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  exact hs ((hfix' s).symm.trans (horth b' hne s))

/-- The unique block index of a simple `A`-module. -/
noncomputable def blockOf {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (bd : BlockData k A)
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    Fin bd.numBlocks :=
  (exists_unique_block bd S).choose

lemma blockOf_idem_self {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (bd : BlockData k A)
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] (s : S) :
    bd.idem (blockOf bd S) • s = s :=
  (exists_unique_block bd S).choose_spec.1.1 s

lemma blockOf_idem_ne {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (bd : BlockData k A)
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S]
    {b : Fin bd.numBlocks} (hb : b ≠ blockOf bd S) (s : S) :
    bd.idem b • s = 0 :=
  (exists_unique_block bd S).choose_spec.1.2 b hb s

/-- Any two simple `A`-modules in the same block are `A`-linearly isomorphic. -/
lemma same_block_equiv {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (bd : BlockData k A)
    (b : Fin bd.numBlocks)
    (S₁ S₂ : Type*) [AddCommGroup S₁] [Module A S₁] [IsSimpleModule A S₁]
    [AddCommGroup S₂] [Module A S₂] [IsSimpleModule A S₂]
    (h₁ : blockOf bd S₁ = b) (h₂ : blockOf bd S₂ = b) :
    Nonempty (S₁ ≃ₗ[A] S₂) := by
  let R := Matrix (Fin (bd.d b)) (Fin (bd.d b)) (bd.D b)
  let liftR : R → A := fun X =>
    (Ideal.Quotient.mk_surjective (bd.equiv.symm (Pi.single b X))).choose
  have hliftR : ∀ X : R, bd.equiv (Ideal.Quotient.mk _ (liftR X)) = Pi.single b X := by
    intro X
    have h := (Ideal.Quotient.mk_surjective (bd.equiv.symm (Pi.single b X))).choose_spec
    simp [liftR, h]
  let module₁ : Module R S₁ :=
    { smul := fun X s => liftR X • s
      one_smul := fun s => by
        have h := smul_eq_of_mk_eq bd (S := S₁) (a₁ := liftR 1) (a₂ := bd.idem b)
          (by rw [hliftR, bd.idem_mk]) s
        change liftR 1 • s = s
        rw [h, ← h₁, blockOf_idem_self]
      mul_smul := fun X Y s => by
        change liftR (X * Y) • s = liftR X • (liftR Y • s)
        rw [← mul_smul]
        refine smul_eq_of_mk_eq bd ?_ s
        ext b' i j
        simp only [map_mul, hliftR, Pi.mul_apply]
        by_cases h' : b' = b
        · subst h'; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne h']
      smul_zero := fun X => smul_zero (liftR X)
      smul_add := fun X s₁ s₂ => smul_add (liftR X) s₁ s₂
      add_smul := fun X Y s => by
        change liftR (X + Y) • s = liftR X • s + liftR Y • s
        rw [← add_smul]
        refine smul_eq_of_mk_eq bd ?_ s
        ext b' i j
        simp only [map_add, hliftR, Pi.add_apply]
        by_cases h' : b' = b
        · subst h'
          simp only [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne h', Matrix.add_apply]
      zero_smul := fun s => by
        change liftR 0 • s = 0
        have h := smul_eq_of_mk_eq bd (S := S₁) (a₁ := liftR 0) (a₂ := 0)
          (by simp [hliftR]) s
        simpa using h }
  let module₂ : Module R S₂ :=
    { smul := fun X s => liftR X • s
      one_smul := fun s => by
        have h := smul_eq_of_mk_eq bd (S := S₂) (a₁ := liftR 1) (a₂ := bd.idem b)
          (by rw [hliftR, bd.idem_mk]) s
        change liftR 1 • s = s
        rw [h, ← h₂, blockOf_idem_self]
      mul_smul := fun X Y s => by
        change liftR (X * Y) • s = liftR X • (liftR Y • s)
        rw [← mul_smul]
        refine smul_eq_of_mk_eq bd ?_ s
        ext b' i j
        simp only [map_mul, hliftR, Pi.mul_apply]
        by_cases h' : b' = b
        · subst h'; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne h']
      smul_zero := fun X => smul_zero (liftR X)
      smul_add := fun X s₁ s₂ => smul_add (liftR X) s₁ s₂
      add_smul := fun X Y s => by
        change liftR (X + Y) • s = liftR X • s + liftR Y • s
        rw [← add_smul]
        refine smul_eq_of_mk_eq bd ?_ s
        ext b' i j
        simp only [map_add, hliftR, Pi.add_apply]
        by_cases h' : b' = b
        · subst h'
          simp only [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne h', Matrix.add_apply]
      zero_smul := fun s => by
        change liftR 0 • s = 0
        have h := smul_eq_of_mk_eq bd (S := S₂) (a₁ := liftR 0) (a₂ := 0)
          (by simp [hliftR]) s
        simpa using h }
  letI : Module R S₁ := module₁
  letI : Module R S₂ := module₂
  have hfix₁ (s : S₁) : bd.idem b • s = s := by
    rw [← h₁]
    exact blockOf_idem_self bd S₁ s
  have hfix₂ (s : S₂) : bd.idem b • s = s := by
    rw [← h₂]
    exact blockOf_idem_self bd S₂ s
  have hact₁ (a : A) (s : S₁) :
      a • s = liftR (bd.equiv (Ideal.Quotient.mk _ a) b) • s := by
    calc
      a • s = a • (bd.idem b • s) := by rw [hfix₁ s]
      _ = (a * bd.idem b) • s := by rw [mul_smul]
      _ = (liftR (bd.equiv (Ideal.Quotient.mk _ a) b) * bd.idem b) • s := by
        refine smul_eq_of_mk_eq bd (S := S₁) (a₁ := a * bd.idem b)
          (a₂ := liftR (bd.equiv (Ideal.Quotient.mk _ a) b) * bd.idem b) ?_ s
        ext b' i j
        simp only [map_mul, bd.idem_mk, hliftR, Pi.mul_apply]
        by_cases h' : b' = b
        · subst h'; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne h']
      _ = liftR (bd.equiv (Ideal.Quotient.mk _ a) b) • (bd.idem b • s) := by
        rw [mul_smul]
      _ = liftR (bd.equiv (Ideal.Quotient.mk _ a) b) • s := by
        rw [hfix₁ s]
  have hact₂ (a : A) (s : S₂) :
      a • s = liftR (bd.equiv (Ideal.Quotient.mk _ a) b) • s := by
    calc
      a • s = a • (bd.idem b • s) := by rw [hfix₂ s]
      _ = (a * bd.idem b) • s := by rw [mul_smul]
      _ = (liftR (bd.equiv (Ideal.Quotient.mk _ a) b) * bd.idem b) • s := by
        refine smul_eq_of_mk_eq bd (S := S₂) (a₁ := a * bd.idem b)
          (a₂ := liftR (bd.equiv (Ideal.Quotient.mk _ a) b) * bd.idem b) ?_ s
        ext b' i j
        simp only [map_mul, bd.idem_mk, hliftR, Pi.mul_apply]
        by_cases h' : b' = b
        · subst h'; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne h']
      _ = liftR (bd.equiv (Ideal.Quotient.mk _ a) b) • (bd.idem b • s) := by
        rw [mul_smul]
      _ = liftR (bd.equiv (Ideal.Quotient.mk _ a) b) • s := by
        rw [hfix₂ s]
  haveI : IsSimpleModule R S₁ := by
    letI : Nontrivial S₁ := IsSimpleModule.nontrivial A S₁
    letI : Nontrivial (Submodule R S₁) :=
      ⟨⟨⊥, ⊤, by
        intro h
        obtain ⟨s, hs⟩ := exists_ne (0 : S₁)
        have hsbot : s ∈ (⊥ : Submodule R S₁) :=
          h ▸ (trivial : s ∈ (⊤ : Submodule R S₁))
        exact hs (by simpa using hsbot)⟩⟩
    refine (isSimpleModule_iff R S₁).mpr ⟨?_⟩
    intro U
    let UA : Submodule A S₁ :=
        { carrier := U
          add_mem' := U.add_mem'
          zero_mem' := U.zero_mem'
          smul_mem' := fun a s hs => by
            change a • s ∈ U
            rw [hact₁ a s]
            exact U.smul_mem (bd.equiv (Ideal.Quotient.mk _ a) b) hs }
    rcases eq_bot_or_eq_top UA with hbot | htop
    · exact Or.inl (by
        ext s
        simpa [UA] using (SetLike.ext_iff.mp hbot s))
    · exact Or.inr (by
        ext s
        simpa [UA] using (SetLike.ext_iff.mp htop s))
  haveI : IsSimpleModule R S₂ := by
    letI : Nontrivial S₂ := IsSimpleModule.nontrivial A S₂
    letI : Nontrivial (Submodule R S₂) :=
      ⟨⟨⊥, ⊤, by
        intro h
        obtain ⟨s, hs⟩ := exists_ne (0 : S₂)
        have hsbot : s ∈ (⊥ : Submodule R S₂) :=
          h ▸ (trivial : s ∈ (⊤ : Submodule R S₂))
        exact hs (by simpa using hsbot)⟩⟩
    refine (isSimpleModule_iff R S₂).mpr ⟨?_⟩
    intro U
    let UA : Submodule A S₂ :=
        { carrier := U
          add_mem' := U.add_mem'
          zero_mem' := U.zero_mem'
          smul_mem' := fun a s hs => by
            change a • s ∈ U
            rw [hact₂ a s]
            exact U.smul_mem (bd.equiv (Ideal.Quotient.mk _ a) b) hs }
    rcases eq_bot_or_eq_top UA with hbot | htop
    · exact Or.inl (by
        ext s
        simpa [UA] using (SetLike.ext_iff.mp hbot s))
    · exact Or.inr (by
        ext s
        simpa [UA] using (SetLike.ext_iff.mp htop s))
  obtain ⟨eR⟩ := IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule R S₁ S₂
  refine ⟨{ toFun := eR
            invFun := eR.symm
            left_inv := eR.left_inv
            right_inv := eR.right_inv
            map_add' := eR.map_add'
            map_smul' := fun a s => by
              calc
                eR (a • s) =
                    eR (liftR (bd.equiv (Ideal.Quotient.mk _ a) b) • s) := by
                  rw [hact₁ a s]
                _ =
                    liftR (bd.equiv (Ideal.Quotient.mk _ a) b) • eR s :=
                  eR.map_smul _ _
                _ = a • eR s := (hact₂ a (eR s)).symm
                _ = (RingHom.id A) a • eR s := by simp }⟩

end BrauerNesbitt
