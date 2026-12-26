import Erdos1189.RoundedLog
/-! Check all four hypotheses for simultaneous short representatives. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
open Real
variable {B C h r : ℕ} {K : ℝ} {f : ℕ → ℕ}
variable (z : Window K k)
include z

theorem Window.rate_long : k * Incidence.rate 2 (arity k) ≤ (1:ℝ)/16 := by
  have p := z.pos
  have t := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/(3*2))
  have g := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
  unfold Incidence.rate
  rw [←Real.log_le_log_iff (by positivity) (by norm_num),log_mul (by positivity) (by positivity),
    log_pow,one_div,log_inv]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (arity k)),z.long,z.arity_bounds.1,g]

theorem Window.rate_thin : k * Incidence.rate (thin k) 3 ≤ (1:ℝ)/16 := by
  have t := z.lp
  have p := z.yp
  have g : 100 * log k ^ 15 ≤ sqrt k :=
    (mul_le_mul_of_nonneg_right z.long (by positivity)).trans (by
      rw [←pow_succ']; exact z.fits (by decide))
  unfold Incidence.rate
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left z.thin_bounds.1 (by norm_num))) 3) (Nat.cast_nonneg _)) ?_
  conv_lhs => lhs; rw [←Real.sq_sqrt (Nat.cast_nonneg k)]
  field_simp
  linarith only [g,p]

theorem Window.rate_pairs : weightCut k * Incidence.rate (thin k) 2 ≤ (1:ℝ)/16 := by
  have t := z.lp
  have p := z.yp
  unfold Incidence.rate
  refine le_trans (mul_le_mul z.weight_bound (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left z.thin_bounds.1 (by norm_num))) 2) (by positivity) (by positivity)) ?_
  conv_lhs => lhs; lhs; rw [←Real.sq_sqrt (Nat.cast_nonneg k)]
  field_simp
  nlinarith only [z.long]

theorem Window.rate_short : k * Incidence.rate (broad k) 2 ≤ (1:ℝ)/16 := by
  have p := z.yp
  unfold Incidence.rate
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left z.broad_bounds.1 (by norm_num))) 2) (Nat.cast_nonneg _)) ?_
  conv_lhs => lhs; rw [←Real.sq_sqrt (Nat.cast_nonneg k)]
  field_simp
  norm_num

theorem Window.scales :
    Incidence.Scales k (arity k) (thin k) (thin k) (broad k) (weightCut k) :=
  ⟨z.many.1,z.many.2.1,le_rfl,z.many.2.2,z.rate_long,z.rate_thin,z.rate_pairs,z.rate_short⟩

end
end Erdos1189.Refined
