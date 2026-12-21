import OMAStatements.S_oeis_a326825

namespace OMA.R_oeis_a326825_R1
open OMA.S_oeis_a326825

/-- A step beginning at n ≥ 3 grows by less than a factor of four. -/
private lemma nextTri_lt (n : Nat) (hn : 3 ≤ n) : nextTri n < 3*n := by
  let T : Nat → Nat := fun m => m*(m+1)/2
  have ex : ∃ m, n < T m := by
    refine ⟨2*n+1, ?_⟩
    dsimp [T]
    have h : 2*n+2 ≤ (2*n+1)*(2*n+2) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2*n+2) (show 1≤2*n+1 by omega)
    have hh : n+1 ≤ (2*n+1)*(2*n+1+1)/2 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by
        have he : 2*n+1+1 = 2*n+2 := by omega
        rw [he]
        calc (n+1)*2 = 2*n+2 := by omega
             _ ≤ (2*n+1)*(2*n+2) := h)
    omega
  let m := Nat.find ex
  have val : n < T m := Nat.find_spec ex
  have hm : 3 ≤ m := by
    by_contra hh
    push Not at hh
    interval_cases m <;> simp [T] at val <;> omega
  have hmSmall : m - 1 < Nat.find ex := by
    change m - 1 < m
    omega
  have prev : T (m-1) ≤ n := Nat.le_of_not_gt (Nat.find_min ex hmSmall)
  have hb : (m-1)*((m-1)+1) < (n+1)*2 := by
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp (Nat.lt_succ_of_le prev)
  have hpred : m-1+1=m := by omega
  have hmul : m*(m+1) ≤ 2*((m-1)*((m-1)+1)) := by
    calc
      m*(m+1) ≤ m*(2*(m-1)) := Nat.mul_le_mul_left m (by omega)
      _ = 2*((m-1)*((m-1)+1)) := by rw [hpred]; ring
  have small : T m < 3*n := by
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)
  have pick : T m ∈ {t : Nat | n < t ∧ ∃ j : Nat, t = j*(j+1)/2} := ⟨val,m,rfl⟩
  exact lt_of_le_of_lt (Nat.sInf_le pick) small

private lemma even_step (n : Nat) (h : n%2=0) : f n = n/2 := by simp [f,h]
private lemma step_pos (n : Nat) (hn : 1≤n) : 1≤f n := by
  unfold f
  split_ifs <;> omega
private lemma growth (n : Nat) (hn : 3 ≤ n) : f n < 4*n := by
  unfold f
  split_ifs with h
  · omega
  · have h := nextTri_lt n hn
    omega

private lemma half4 (n : Nat) (h : n%4=0) : f (f n) = n/4 := by
  calc
    f (f n) = f (n/2) := congrArg f (even_step n (by omega))
    _ = (n/2)/2 := even_step _ (by omega)
    _ = n/4 := by omega
private lemma half16 (n : Nat) (h : n%16=0) : f (f (f (f n))) = n/16 := by
  calc
    f (f (f (f n))) = f (f (n/4)) := congrArg (fun m => f (f m)) (half4 n (by omega))
    _ = (n/4)/4 := half4 _ (by omega)
    _ = n/16 := by omega

/-- The remaining 1 mod 4 starts survive both short descent tests. -/
def H1 : Prop :=
  ∀ n : Nat, 3 ≤ n → n % 4 = 1 → f n % 4 ≠ 0 → f (f n) % 16 ≠ 0 →
    ∃ i : Nat, f^[i] n = 1 ∨ f^[i] n = 5
/-- The remaining 3 mod 4 starts survive both short descent tests. -/
def H2 : Prop :=
  ∀ n : Nat, 3 ≤ n → n % 4 = 3 → f n % 4 ≠ 0 → f (f n) % 16 ≠ 0 →
    ∃ i : Nat, f^[i] n = 1 ∨ f^[i] n = 5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326825.main := by
  intro one three n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hs : n<3
    · interval_cases n
      · exact ⟨0,Or.inl rfl⟩
      · exact ⟨1,Or.inl (by simp [f])⟩
    have hl : 3≤n := by omega
    have reduce (k : Nat) (hp : 1≤f^[k] n) (hq : f^[k] n<n) :
        ∃ i : Nat, f^[i] n = 1 ∨ f^[i] n = 5 := by
      obtain ⟨j,hj⟩ := ih (f^[k] n) hq hp
      exact ⟨j+k, by simpa only [Function.iterate_add_apply] using hj⟩
    by_cases shrinks : f n<n
    · apply reduce 1
      · simpa using step_pos n hn
      · simpa using shrinks
    have ho : n%2=1 := by
      by_contra h
      have h₂ : n%2=0 := by omega
      rw [even_step n h₂] at shrinks
      omega
    have g1 := growth n hl
    have g2 := growth (f n) (by omega)
    have u1 := step_pos n hn
    have u2 := step_pos (f n) u1
    by_cases h4 : f n % 4=0
    · have eq : f^[3] n = f n / 4 := by
        change f (f (f n)) = f n / 4
        exact half4 _ h4
      apply reduce 3 <;> rw [eq] <;> omega
    by_cases h16 : f (f n) % 16=0
    · have eq : f^[6] n = f (f n) / 16 := by
        change f (f (f (f (f (f n))))) = f (f n) / 16
        exact half16 _ h16
      apply reduce 6 <;> rw [eq] <;> omega
    by_cases h₁ : n%4=1
    · exact one n hl h₁ h4 h16
    · exact three n hl (by omega) h4 h16

end OMA.R_oeis_a326825_R1

