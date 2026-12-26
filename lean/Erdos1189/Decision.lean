import Erdos1189.Minimax
import Erdos1189.AllPools
import Erdos1189.Small
import Mathlib.Analysis.Asymptotics.Defs

/-! The value for (ii) is computed by the order-statistic rule.
The total pair is constrained only when the class is inhabited.
Transport.hallValue returns none exactly on empty sizes.
Transport.solve independently computes the same value by divisor descent. -/
namespace Erdos1189
open Filter Asymptotics

def erdos_1189.parts.ii.answer : ℕ → ℕ × ℕ := fun k =>
  ((Transport.hallValue k).getD 0, 3 * 2^(k-3))

theorem erdos_1189.parts.ii (k : ℕ)
    (hk : ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k) :
    IsLeast (largestModulus k) (erdos_1189.parts.ii.answer k).1 ∧
      IsGreatest (largestModulus k) (erdos_1189.parts.ii.answer k).2 := by
  have h := (admissible_size k).mp hk
  obtain ⟨n,hn,hlo⟩ := Transport.hallValue_exact h
  unfold erdos_1189.parts.ii.answer
  rw [hn]
  exact ⟨hlo,sharp_maximum k h⟩

theorem solve_none {k : ℕ} : Transport.solve k = none ↔ k < 5 := by
  rw [←Grid.minimum_none,←Transport.solve_eq]
  simp

theorem pointwise_linear : ∃ C : ℕ, ∀ k ≥ 5,
    k+1 ≤ (erdos_1189.parts.ii.answer k).1 ∧ (erdos_1189.parts.ii.answer k).1 ≤ C*k := by
  obtain ⟨C,h⟩ := minimum_linear
  refine ⟨C,fun k hk => ?_⟩
  obtain ⟨n,e,l,u⟩ := h k hk
  unfold erdos_1189.parts.ii.answer
  rw [Transport.hallValue_eq,Transport.hunt_eq,e]
  exact ⟨l,u⟩

theorem minimum_theta :
    (fun k : ℕ => ((erdos_1189.parts.ii.answer k).1 : ℝ)) =Θ[atTop] (fun k : ℕ => (k : ℝ)) := by
  obtain ⟨C,h⟩ := pointwise_linear
  constructor
  · apply IsBigO.of_bound (C : ℝ)
    filter_upwards [eventually_ge_atTop 5] with k hk
    simp only [Real.norm_eq_abs,Nat.abs_cast]
    exact_mod_cast (h _ hk).2
  · apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop 5] with k hk
    simp only [Real.norm_eq_abs,Nat.abs_cast,one_mul]
    exact_mod_cast (Nat.le_succ k).trans (h _ hk).1

theorem downward_jump :
    (erdos_1189.parts.ii.answer 8).1 = 36 ∧ (erdos_1189.parts.ii.answer 9).1 = 30 := by
  unfold erdos_1189.parts.ii.answer
  rw [Transport.hallValue_eq,Transport.hallValue_eq,Transport.hunt_eq,Transport.hunt_eq,
    Small.values.2.2.2.1,Small.values.2.2.2.2]
  exact ⟨rfl,rfl⟩
end Erdos1189

namespace Erdos1189.Transport
open Finset Grid
variable {k x : ℕ}

theorem strategies (k : ℕ) : hunt k = (solve k).map Prod.fst :=
  (hunt_eq k).trans (solve_eq k).symm

theorem hall_strategies (k : ℕ) : hallValue k = (solve k).map Prod.fst :=
  (hallValue_eq k).trans (strategies k)

theorem hall_none {k : ℕ} : hallValue k = none ↔ k < 5 := by
  rw [hallValue_eq,hunt_none]

theorem accept_value (h : 5 ≤ k) :
    (erdos_1189.parts.ii.answer k).1 = x ↔ ∃ A P, acceptPair k x A P = true := by
  rw [← accept_iff]
  have low := (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1
  exact ⟨fun e => e ▸ low,fun v => low.unique v⟩

end Erdos1189.Transport
