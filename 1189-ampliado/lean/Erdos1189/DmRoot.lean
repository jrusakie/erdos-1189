import Erdos1189.DmBand
import Mathlib.Data.Nat.Sqrt

/-! The harmonic and counting measures on the top half of the log scale. -/
namespace Erdos1189.Dense
open Finset Filter Real Topology
open scoped Classical
noncomputable section

def over (x : ℕ) := slice x.sqrt x

theorem root_top : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a^2)] with n u
  exact Nat.le_sqrt'.mpr u

theorem root_log : Tendsto (fun n : ℕ => log n / log n.sqrt) atTop (𝓝 2) := by
  have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp root_top
  have x := ((tendsto_log_atTop.comp t).inv_tendsto_atTop.const_mul 2).const_add 2
  simp only [Pi.inv_apply,Function.comp_apply,mul_zero,add_zero] at x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds x ?_ ?_
  · filter_upwards [root_top.eventually (eventually_gt_atTop 1)] with n p
    have g : (1:ℝ) < n.sqrt := by exact_mod_cast p
    have d := log_le_log (show (0:ℝ) < (n.sqrt:ℝ)^2 by positivity)
      (by exact_mod_cast Nat.sqrt_le' n : (n.sqrt:ℝ)^2 ≤ n)
    rw [log_pow,Nat.cast_ofNat] at d
    exact (le_div_iff₀ (log_pos g)).mpr d
  · filter_upwards [root_top.eventually (eventually_gt_atTop 1)] with n p
    have g : (1:ℝ) < n.sqrt := by exact_mod_cast p
    have l := log_pos g
    have v : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.sqrt_pos.mp (by omega : 0 < n.sqrt))
    have d := log_le_log v (show (n:ℝ) ≤ (2*n.sqrt:ℝ)^2 from
      (show (n:ℝ) ≤ ((n.sqrt:ℝ)+1)^2 by exact_mod_cast (Nat.lt_succ_sqrt' n).le).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) 2))
    rw [log_pow,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at d
    rw [div_le_iff₀ l,add_mul,mul_assoc,inv_mul_cancel₀ l.ne']
    linarith only [d,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem over_mass :
    Tendsto (fun n : ℕ => sliceSum n.sqrt n) atTop (𝓝 (log 2)) :=
  slice_limit (by norm_num) root_top (Eventually.of_forall Nat.sqrt_le_self) root_log

theorem slice_card_bound {m n : ℕ} (u : 1 < m) (t : 0 < n) :
    ((slice m n).card:ℝ) / n ≤ 3 * (log m)⁻¹ := by
  have s : slice m n ⊆ Nat.primesLE n := by rw [slice_eq]; exact sdiff_subset
  have p := log_pos (by exact_mod_cast u : (1:ℝ)<m)
  have f : ((slice m n).card:ℝ)*log m ≤ Chebyshev.theta n := by
    rw [Chebyshev.theta_eq_sum_primesLE_log,←nsmul_eq_mul,←sum_const]
    apply (sum_le_sum_of_subset_of_nonneg s (fun i h _ =>
      log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_le))).trans'
    exact sum_le_sum fun i h => log_le_log (by exact_mod_cast (show 0<m by omega) : (0:ℝ)<m)
      (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp h).1).1.le)
  have w := f.trans (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _))
  have v := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))
    (Nat.cast_nonneg n)
  rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity) p]
  linarith only [w,v]

theorem slice_card_limit {f g : ℕ → ℕ} (h : Tendsto f atTop atTop)
    (w : ∀ᶠ n in atTop, 0 < g n) :
    Tendsto (fun n => ((slice (f n) (g n)).card:ℝ) / g n) atTop (𝓝 0) := by
  have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp h
  have x := (tendsto_log_atTop.comp t).inv_tendsto_atTop.const_mul 3
  rw [mul_zero] at x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds x
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [h.eventually (eventually_gt_atTop 1),w] with n p v
  exact slice_card_bound p v

end
end Erdos1189.Dense
