import FormalConjectures.OEIS.«287616»

/- # A287616 via binary norms and descent in a single sector

For fixed z, write the residual 6n + 1 - 3z(5z+1) as a² + 3b².
The two rotations give 3u² + v² = 4(a² + 3b²). We need u odd and v ≡ 1 mod 6.
Only a ≡ 2 mod 3 with a > 3b can obstruct both rotations.
-/

namespace OMA.R_OeisA287616_conjecture_R3

/-- Find a heptagonal shift leaving an unrestricted binary norm. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ a b z : ℕ, a^2 + 3*b^2 + 3*z*(5*z+1) = 6*n+1

/-- In the obstructed sector, change the representation to decrease the
positive gap or exit the sector. The shift z may change. -/
def H2 : Prop :=
  ∀ n a b z : ℕ, a^2 + 3*b^2 + 3*z*(5*z+1) = 6*n+1 →
    a % 3 = 2 → 3*b < a →
    ∃ c d w : ℕ, c^2 + 3*d^2 + 3*w*(5*w+1) = 6*n+1 ∧
      (c % 3 = 1 ∨ c - 3*d < a - 3*b)

lemma evenProduct (t k : ℕ) (hk : k % 2 = 1) : t*(k*t+1) % 2 = 0 := by
  rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod k, hk]
  rcases (show t%2 = 0 ∨ t%2 = 1 by omega) with ht | ht <;> rw [ht]

lemma decode (n z u v : ℕ)
    (h : 3*u^2 + v^2 + 12*z*(5*z+1) = 24*n+4)
    (hu : u%2 = 1) (hv : v%6 = 1) : OeisA287616.A n := by
  obtain ⟨x, rfl⟩ : ∃ x, u = 2*x+1 := ⟨u/2, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, v = 6*y+1 := ⟨v/6, by omega⟩
  refine ⟨x, y, z, ?_⟩
  have hx := evenProduct x 1 rfl
  rw [Nat.one_mul] at hx
  have hy := evenProduct y 3 rfl
  have hz := evenProduct z 5 rfl
  have he : x*(x+1) + y*(3*y+1) + z*(5*z+1) = 2*n := by linarith only [h]
  omega

lemma residue (n a b z : ℕ)
    (h : a^2 + 3*b^2 + 3*z*(5*z+1) = 6*n+1) (ha : a%3 ≠ 1) : a%3 = 2 := by
  rw [Nat.mul_assoc 3 z] at h
  have hh : a^2%3 = 1 := by omega
  rw [Nat.pow_mod] at hh
  by_contra hn
  rw [show a%3 = 0 by omega] at hh
  contradiction

lemma rotate (n a b z : ℕ)
    (h : a^2 + 3*b^2 + 3*z*(5*z+1) = 6*n+1)
    (good : a%3 = 1 ∨ a ≤ 3*b) : OeisA287616.A n := by
  have hz := evenProduct z 5 rfl
  have hp : (a+b)%2 = 1 := by
    have e : a^2 + 3*b^2 + 3*(z*(5*z+1)) = 6*n+1 := by linarith only [h]
    have sq (t : ℕ) : t^2%2 = t%2 := by
      rw [Nat.pow_mod]
      rcases (show t%2 = 0 ∨ t%2 = 1 by omega) with ht | ht <;> rw [ht]
    have := sq a
    have := sq b
    omega
  by_cases ha : a%3 = 1
  · rcases le_total b a with hba | hab
    · apply decode n z (a-b) (a+3*b) _ (by omega) (by omega)
      have : a-b+b = a := by omega
      grind
    · apply decode n z (b-a) (a+3*b) _ (by omega) (by omega)
      have : b-a+a = b := by omega
      grind
  · have hm := residue n a b z h ha
    apply decode n z (a+b) (3*b-a) _ hp (by omega)
    have : 3*b-a+a = 3*b := by omega
    grind

theorem main : H1 → H2 → type_of% @OeisA287616.conjecture := by
  intro seed step n
  obtain ⟨a,b,z,h⟩ := seed n
  suffices ∀ k a b z : ℕ, a - 3*b = k →
      a^2 + 3*b^2 + 3*z*(5*z+1) = 6*n+1 → OeisA287616.A n from
    this _ a b z rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i j w hk he
    by_cases good : i%3 = 1 ∨ i ≤ 3*j
    · exact rotate n i j w he good
    have hm := residue n i j w he (by omega)
    obtain ⟨c,d,t,ht,hnext⟩ := step n i j w he hm (by omega)
    rcases hnext with hgood | hlt
    · exact rotate n c d t ht (.inl hgood)
    · exact ih (c - 3*d) (by omega) c d t rfl ht

end OMA.R_OeisA287616_conjecture_R3
