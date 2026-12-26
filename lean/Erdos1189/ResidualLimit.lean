import Erdos1189.RefinedEstimate
/-! The selected basket transfer on the scale of k. Squeeze by fixed
thresholds on both sides. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
open Real 
variable {B C h r : ℕ} {K : ℝ} {f : ℕ → ℕ}

theorem selected_upper (h : 0 < k) (v : radius k ≤ d) :
    ∑ i ∈ selected k, benefit (radius k) i ≤ payout d := by
  have t := (greedy_high h).2
  exact (sum_le_sum (s:=selected k) (fun _ m => benefit_mono (radius_pos h) v (t m))).trans
    (sum_le_sum_of_subset_of_nonneg (t.trans (basket_mono (radius_pos h) v))
      (fun _ m _ => benefit_nn ((radius_pos h).trans_le v) m))

theorem Fast.simple (z : Fast k) : radius k ≤ k :=
  le_trans (le_mul_of_one_le_right (radius_pos z.1).le
    (by linarith [log_nonneg (by simp : (1:ℝ) ≤ (k:ℝ)+1)])) z.2.2

theorem residual_upper (u : Fast k) (x : 0 < X k) (l : radius k ≤ a * X k) :
    residual k ≤ payout (a*X k) / k - log (radius k / X k) +
      radius k * log k / k + deviation k / k := by
  have w : (0:ℝ) < k := by exact_mod_cast u.1
  have g := selected_upper u.1 l
  have t := price_at_least u.1
  rw [selected_at u.1 (radius_pos u.1)] at t
  have b := (mul_le_mul_of_nonneg_right (tail_bound u.1) (log_nonneg (radius_one u.1))).trans
    (mul_le_mul_of_nonneg_left (log_le_log (radius_pos u.1) u.simple) (radius_pos u.1).le)
  rw [residual,log_div (radius_pos u.1).ne' x.ne',deviation]
  field_simp
  linarith only [g,t,b]

theorem upper_open (w : secondCoef < b) : ∀ᶠ k : ℕ in atTop, residual k < b := by
  have t : Tendsto (fun n => root/shrink n) atTop (𝓝 root) := by
    have y := (tendsto_const_nhds (x:=root)).div shrink_top one_ne_zero
    rw [div_one] at y
    exact y
  have r := ((coefficient_cont.tendsto root).comp t).sub_const (log root)
  obtain ⟨n,e⟩ := (r.eventually (gt_mem_nhds w)).exists
  have v := div_pos root_pos (shrink_pos n)
  have f : root < root/shrink n :=
    (lt_div_iff₀ (shrink_pos n)).mpr (mul_lt_of_lt_one_right root_pos (shrink_lt n))
  have z := (((payout_limit v).sub (radius_limit.log root_pos.ne')).add
    (tinyRadius 1)).add error_small
  simp only [add_zero,pow_one] at z
  filter_upwards [fast_eventually,Xtop.eventually (eventually_gt_atTop 0),
    post_upper f,z.eventually (gt_mem_nhds e)] with k u x l q
  exact lt_of_le_of_lt (residual_upper u x l) q

theorem residual_limit : Tendsto residual atTop (𝓝 secondCoef) :=
  tendsto_order.mpr ⟨fun _ h => lower_open h,fun _ h => upper_open h⟩

end
end Erdos1189.Refined
