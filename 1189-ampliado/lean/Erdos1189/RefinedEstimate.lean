import Erdos1189.FullPrice
/-! Explicit error for the expression with a sum of exact factorial prices. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
open Real 
variable {B C h r : ℕ} {K : ℝ} {f : ℕ → ℕ}

open Asymptotics
def scaleE (k : ℕ) := (k:ℝ) * (log (log k))^2 / sqrt (log k)
def deviation (k : ℕ) := log (irreducibleCount k:ℝ) - J k + fullPrice k

theorem refined_estimate : deviation =O[atTop] scaleE := by
  obtain ⟨K,v⟩ := window_eventually
  apply IsBigO.of_bound (4 * constantE K)
  filter_upwards [v,(tendsto_log_atTop.comp logtop).eventually (eventually_ge_atTop 1)] with k z e
  change 1 ≤ log (log k) at e
  have t : allowanceE k ≤ 4 * scaleE k := by
    have q := pow_le_pow_left₀ (by linarith [slow_ge z.l1] : 0 ≤ slow k)
      (by unfold slow; linarith : slow k ≤ 2*log (log k)) 2
    have y := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg k)) z.zp.le
    exact y.trans_eq (by unfold scaleE; ring)
  have f : 0 ≤ constantE K := by unfold constantE surcharge; positivity
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact z.uniform.trans (by
    linarith only [mul_le_mul_of_nonneg_left (t.trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))) f])

theorem scaleE_small : scaleE =o[atTop] (fun k : ℕ => (k:ℝ)) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop 0] with k p
    exact fun e => ((Nat.cast_pos.mpr p : (0:ℝ)<k).ne' e).elim
  have g := ((isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero).comp logtop
  apply g.congr'
  filter_upwards [eventually_gt_atTop 0] with k p
  change log (log k)^((2:ℕ):ℝ) / (log k)^((1:ℝ)/2) = scaleE k / k
  rw [Real.rpow_natCast,←sqrt_eq_rpow,scaleE]
  have v : (0:ℝ) < k := by exact_mod_cast p
  field_simp

theorem error_small :
    Tendsto (fun k : ℕ => deviation k / k) atTop (𝓝 0) :=
  (refined_estimate.trans_isLittleO scaleE_small).tendsto_div_nhds_zero

end
end Erdos1189.Refined
