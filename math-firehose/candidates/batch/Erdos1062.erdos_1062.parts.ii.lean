import FormalConjectures.ErdosProblems.«1062»

/-!
# Phase 9 salvo - target `Erdos1062.erdos_1062.parts.ii`

Status: UNVERIFIED decomposition artifact, not a solution. No Lean toolchain
was available on the producing host, so nothing in this file was compiled or
kernel-checked.

The target states that the limiting density of `f n / n` exists and that its
limit is irrational. The cached upstream source marks it `research open,
question`, and the OMA catalogue entry for this id has `solved: false`; both
conjuncts are open problems (Erdos asked whether the limit exists and whether
it is irrational).

A note on the obvious shortcut: the imported declaration
`Erdos1062.erdos_1062.parts.ii` is itself backed by a hole at this upstream
commit, so reusing it would be circular and would be rejected by the axiom
audit (it depends on `sorryAx`). It is not used here.

What is written below, from the definitions and the upstream-proved
`erdos_1062.variants.lower_bound`:

* `Erdos1062.f_mono`        : `f` is monotone;
* `Erdos1062.f_le`          : `f n <= n`;
* `Erdos1062.two_thirds_le` : `2 n / 3 <= f n` over the reals.

`Erdos1062.exists_irrational_limit_of` reduces the target to its two open
inputs (limit existence and irrationality of the limit); the final
`OMA.solution` applies it and is deliberately left with those two goals
unsolved.
-/

open Filter
open scoped Topology

namespace Erdos1062

theorem f_mono : Monotone f := by
  intro m n hmn
  classical
  unfold f
  refine Nat.findGreatest_mono ?_ hmn
  intro k hk
  obtain ⟨A, hA, hff, hcard⟩ := hk
  exact ⟨A, fun a ha => ⟨(hA ha).1, le_trans (hA ha).2 hmn⟩, hff, hcard⟩

theorem f_le (n : ℕ) : f n ≤ n := by
  classical
  unfold f
  exact Nat.findGreatest_le n

theorem two_thirds_le (n : ℕ) : 2 * (n : ℝ) / 3 ≤ (f n : ℝ) := by
  have h := erdos_1062.variants.lower_bound n
  have h1 : 2 * (n : ℝ) / 3 ≤ (⌈2 * n / 3 : ℝ⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈2 * n / 3 : ℝ⌉₊ : ℝ) ≤ (f n : ℝ) := Nat.cast_le.mpr h
  exact le_trans h1 h2

theorem exists_irrational_limit_of
    (hconv : ∃ l : ℝ, Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 l))
    (hirr : ∀ l : ℝ, Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 l) → Irrational l) :
    ∃ l : ℝ, Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 l) ∧ Irrational l := by
  obtain ⟨l, hl⟩ := hconv
  exact ⟨l, hl, hirr l hl⟩

end Erdos1062

theorem OMA.solution : type_of% @Erdos1062.erdos_1062.parts.ii := by
  refine Erdos1062.exists_irrational_limit_of ?_ ?_
