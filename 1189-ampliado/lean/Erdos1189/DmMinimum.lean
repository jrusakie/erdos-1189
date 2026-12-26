import Erdos1189.DmExactMinimum

namespace Erdos1189.Dense
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b : ℝ} {k n J : ℕ}

/-! Saturation gives the asymptotic minimum at every large cardinality
and a uniform bound on the number of missing smooth labels. -/

theorem density_positive : 0 < 1 - log 2 := by
  have t := log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1)
  linarith

theorem minimum_limit (h : Saturation) :
    Tendsto (fun k : ℕ => (((erdos_1189.parts.ii.answer k).1 : ℕ):ℝ) / k)
      atTop (𝓝 ((1-Real.log 2)⁻¹)) := by
  simpa only [Pi.inv_apply,inv_div] using (answer_ratio h).inv₀ density_positive.ne'

theorem minimum_gap (h : Saturation) :
    Tendsto (fun k : ℕ => (((smooth (erdos_1189.parts.ii.answer k).1).card:ℝ) - k) / k)
      atTop (𝓝 0) := by
  have g := ((smooth_limit.comp answer_top).mul (minimum_limit h)).sub_const 1
  rw [mul_inv_cancel₀ density_positive.ne',sub_self] at g
  refine g.congr' ?_
  filter_upwards [eventually_gt_atTop 0,answer_top.eventually (eventually_gt_atTop 0)]
    with k u v
  change ((smooth (erdos_1189.parts.ii.answer k).1).card:ℝ) /
    (erdos_1189.parts.ii.answer k).1 * ((erdos_1189.parts.ii.answer k).1 / (k:ℝ)) - 1 = _
  field_simp

theorem minimum_missing (h : Saturation) :
    Tendsto (fun k : ℕ => (((smooth (erdos_1189.parts.ii.answer k).1).card - k : ℕ):ℝ) / k)
      atTop (𝓝 0) := by
  refine (minimum_gap h).congr' ?_
  filter_upwards [eventually_ge_atTop 5] with k t
  rw [Nat.cast_sub (answer_count t)]

theorem all_minimizers (h : Saturation) {ε : ℝ} (t : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n, IsLeast (largestModulus k) n →
      ∀ A : Finset ℕ, IsIrreducibleCoveringSet A → A.card = k → IsGreatest (A : Set ℕ) n →
        A ⊆ smooth n ∧ (((smooth n \ A).card:ℝ) / k < ε) := by
  filter_upwards [(minimum_missing h).eventually (gt_mem_nhds t)] with k b
  intro n g A p s y
  have u := smooth_contains p (n:=n) (fun _ m => y.2 m)
  have f := (erdos_1189.parts.ii k ⟨A,p,s⟩).1.unique g
  refine ⟨u,?_⟩
  rw [card_sdiff_of_subset u,s,←f]
  exact b

end
end Erdos1189.Dense
