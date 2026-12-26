import Erdos1189.KmMass
import Erdos1189.DmSmooth

/-! A one-sided quantitative bound for the smooth part of the stock. -/
namespace Erdos1189.Dense.Km
open Finset Filter Real Topology
open scoped Classical
noncomputable section

theorem smooth_upper : ∀ᶠ x : ℕ in atTop,
    ((smooth x).card:ℝ) ≤ (1-log 2)*x + 200*x/log x := by
  filter_upwards [root_top.eventually (eventually_gt_atTop 1),
    root_log.eventually (gt_mem_nhds (show (2:ℝ)<3 by norm_num))]
    with x h t
  have u : 1 < x := h.trans_le (Nat.sqrt_le_self x)
  have p : 0 < x := by omega
  have r : 1 < (x.sqrt:ℝ) := by exact_mod_cast h
  have v : 0 < log x.sqrt := log_pos r
  have w : 0 < log x := log_pos (by exact_mod_cast u)
  have s : 2 ≤ log x / log x.sqrt := by
    have d := log_le_log (show (0:ℝ) < (x.sqrt:ℝ)^2 by positivity)
      (by exact_mod_cast Nat.sqrt_le' x : (x.sqrt:ℝ)^2 ≤ x)
    rw [log_pow,Nat.cast_ofNat] at d
    exact (le_div_iff₀ v).mpr d
  have a := (abs_le.mp (interval_error h (Nat.sqrt_le_self x))).1
  have b := log_le_log (by norm_num : (0:ℝ)<2) s
  have c := (div_le_iff₀ (by positivity : 0 < (x:ℝ))).mp (slice_card_bound h p)
  have z := sum_le_sum (s:=over x) (fun q m => multiples_ge x (mem_over.mp m).2.pos)
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,←smooth_count] at z
  change (x:ℝ) * sliceSum x.sqrt x - _ ≤ _ at z
  change ((over x).card:ℝ) ≤ _ at c
  have e : (log x.sqrt)⁻¹ ≤ 3*(log x)⁻¹ := by
    rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ v w,one_mul]
    exact ((div_lt_iff₀ v).mp t).le
  have y : log 2 - 42*(log x.sqrt)⁻¹ ≤ sliceSum x.sqrt x := by linarith only [a,b]
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg x),z,c,
    mul_le_mul_of_nonneg_left e (Nat.cast_nonneg x),
    show 0 ≤ (x:ℝ)*(log x)⁻¹ by positivity]

end
end Erdos1189.Dense.Km
