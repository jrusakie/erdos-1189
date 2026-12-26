import Erdos1189.Bonus
/-! Negligible costs and eventual space in the terminal construction. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}

theorem logtop : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_later' (h : 0 < k) (v : 1 ≤ Real.log k) :
    Real.log ((k:ℝ)+1) ≤ 2*Real.log k := by
  have t := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have w : (1:ℝ) ≤ k := by exact_mod_cast h
  have r := Real.log_le_log (by positivity) (show (k:ℝ)+1 ≤ 2*k by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at r
  linarith only [r,t,v]

theorem tinyX (n : ℕ) :
    Tendsto (fun k : ℕ => X k * Real.log k ^ n / k) atTop (𝓝 0) := by
  have e := (Real.isLittleO_pow_log_id_atTop (n:=n*2+1)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have z := e.sqrt
  rw [Real.sqrt_zero] at z
  apply z.congr'
  filter_upwards [eventually_gt_atTop 1] with k h
  have p := Real.log_pos (show (1:ℝ)<k by exact_mod_cast h)
  have w : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  change Real.sqrt (Real.log k ^ (n*2+1) / k) = _
  rw [←Real.sqrt_sq (show 0 ≤ X k * Real.log k ^ n / k by unfold X; positivity),
    div_pow,mul_pow,X,Real.sq_sqrt (by positivity),pow_succ,pow_mul]
  congr 1
  field_simp

theorem tinyRadius (n : ℕ) :
    Tendsto (fun k : ℕ => radius k * Real.log k ^ n / k) atTop (𝓝 0) := by
  have z := radius_limit.mul (tinyX n)
  rw [mul_zero] at z
  apply z.congr'
  filter_upwards [eventually_gt_atTop 1] with k h
  have p := (scales (show (1:ℝ)<k by exact_mod_cast h)).1
  field_simp

theorem fast_eventually : ∀ᶠ k : ℕ in atTop, Fast k := by
  filter_upwards [eventually_gt_atTop 0,logtop.eventually (eventually_ge_atTop 1),
    (tinyRadius 1).eventually (gt_mem_nhds (show (0:ℝ)<1/7 by norm_num))] with k h v q
  rw [pow_one] at q
  have y := (div_lt_iff₀ (show (0:ℝ)<k by exact_mod_cast h)).mp q
  have u := mul_le_mul_of_nonneg_left (log_later' h v) (radius_pos h).le
  exact ⟨h,v,by linarith only [y,u,le_mul_of_one_le_right (radius_pos h).le v]⟩


theorem price_selected (h : 0 < k) (v : 0 < d) (l : d < radius k) :
    paidOrder (greedy k) (span k) ≤ (k:ℝ) * Real.log (radius k) - payout d := by
  have g : payout d ≤ ∑ z ∈ selected k, benefit (radius k) z :=
    (sum_le_sum (s:=basket d) (fun _ m => benefit_mono v l.le m)).trans
      (sum_le_sum_of_subset_of_nonneg (inner h v l) (fun _ m _ =>
        benefit_nn (radius_pos h) ((greedy_high h).2 m)))
  have y : paidOrder (greedy k) (span k) = ∑ z ∈ selected k, penalty z :=
    (sum_image (f:=penalty) (greedy_injective (span_lt h).le)).symm
  rw [y,sum_congr rfl (fun z m => normalize_penalty (radius_pos h)
    (mem_tags.mp (in_selected h m).1).1),sum_sub_distrib,←sum_mul]
  exact sub_le_sub (mul_le_mul_of_nonneg_right (selected_small h).le
    (Real.log_nonneg (radius_one h))) g

def residual (k : ℕ) := (Real.log (irreducibleCount k : ℝ) - J k + k * Real.log (X k)) / k

theorem residual_lower (u : Fast k) (x : 0 < X k) (v : 0 < a) (l : a * X k < radius k) :
    payout (a*X k) / k - Real.log (radius k / X k) - 25 * (radius k * Real.log k ^ 2 / k)
      ≤ residual k := by
  have w : (0:ℝ) < k := by exact_mod_cast u.1
  have y := price_selected u.1 (mul_pos v x) l
  rw [residual, Real.log_div (radius_pos u.1).ne' x.ne']
  field_simp
  linarith only [y,refined_lower u]

theorem lower_open (w : b < secondCoef) : ∀ᶠ k : ℕ in atTop, b < residual k := by
  have t : Tendsto (fun n => root*shrink n) atTop (𝓝 root) := by
    simpa using shrink_top.const_mul root
  have r := ((coefficient_cont.tendsto root).comp t).sub_const (Real.log root)
  obtain ⟨n,e⟩ := (r.eventually (lt_mem_nhds w)).exists
  have v := mul_pos root_pos (shrink_pos n)
  have f := mul_lt_of_lt_one_right root_pos (shrink_lt n)
  have z := ((payout_limit v).sub (radius_limit.log root_pos.ne')).sub
    ((tinyRadius 2).const_mul 25)
  rw [mul_zero,sub_zero] at z
  filter_upwards [fast_eventually,Xtop.eventually (eventually_gt_atTop 0),
    post_lower v f,z.eventually (lt_mem_nhds e)] with k u x l q
  exact lt_of_lt_of_le q (residual_lower u x v l)

end
end Erdos1189.Refined
