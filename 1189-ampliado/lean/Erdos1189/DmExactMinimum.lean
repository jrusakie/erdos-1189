import Erdos1189.Decision
import Erdos1189.DmInterpolation

namespace Erdos1189.Dense
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b : ℝ} {k n J : ℕ}

/-! Bounds at the first component of the exact answer. -/

variable {A : Finset ℕ}

theorem smooth_contains (h : IsIrreducibleCoveringSet A) (v : ∀ a ∈ A, a ≤ n) :
    A ⊆ smooth n := by
  intro z m
  have t := h.1.1 z m
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨t.le,v z m⟩,fun p g w => ?_⟩
  have u : p^1 ∣ period A := by rw [pow_one]; exact w.trans (divides_period m)
  exact power_bound h g (by decide : 0 < 1) u v

theorem answer_least (t : 5 ≤ k) :
    IsLeast (largestModulus k) (erdos_1189.parts.ii.answer k).1 :=
  (erdos_1189.parts.ii k ((admissible_size k).mpr t)).1

theorem answer_le (h : IsIrreducibleCoveringSet A) (m : A.card = k) (v : ∀ a ∈ A, a ≤ n) :
    (erdos_1189.parts.ii.answer k).1 ≤ n := by
  have s := isGreatest_max' A h.1.nonempty
  have u := (erdos_1189.parts.ii k ⟨A,h,m⟩).1.2 ⟨A,h,m,s⟩
  exact u.trans (v _ s.1)

theorem answer_top : Tendsto (fun k : ℕ => (erdos_1189.parts.ii.answer k).1) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop 5] with k h
  exact (Nat.le_succ k).trans (Grid.size_lower (answer_least h).1)

theorem answer_count (t : 5 ≤ k) :
    k ≤ (smooth (erdos_1189.parts.ii.answer k).1).card := by
  obtain ⟨A,g,u,b⟩ := (answer_least t).1
  exact u.ge.trans (card_le_card (smooth_contains g (fun z m => b.2 m)))

theorem answer_ratio (h : Saturation) :
    Tendsto (fun k : ℕ => (k:ℝ) / (erdos_1189.parts.ii.answer k).1)
      atTop (𝓝 (1 - log 2)) := by
  apply tendsto_order.mpr
  constructor
  · intro l r
    obtain ⟨b,t,u⟩ := exists_between r
    filter_upwards [h.cover u,answer_top.eventually (eventually_gt_atTop 0)] with k v e
    by_cases q : 0 ≤ b
    · obtain ⟨x,g,A,j,m,z⟩ := v
      have f := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (answer_le j m z)) q
      exact t.trans_le ((le_div_iff₀ (Nat.cast_pos.mpr e : (0:ℝ)<_)).mpr (f.trans g))
    exact (t.trans_le (le_of_not_ge q)).trans_le (by positivity)
  · intro b r
    have g := (smooth_limit.comp answer_top).eventually (gt_mem_nhds r)
    filter_upwards [g,eventually_ge_atTop 5] with k w t
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr (answer_count t))
      (Nat.cast_nonneg _)) w

end
end Erdos1189.Dense
