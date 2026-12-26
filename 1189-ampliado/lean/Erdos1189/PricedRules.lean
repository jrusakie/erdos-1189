import Erdos1189.CutRates
/-! Check the weight of the two larger alphabets. -/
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

theorem Window.flag_power : flagCap k (weightCut k) + 2 ≤ log k ^ 13 := by
  have v := one_le_pow₀ (n:=12) z.l1
  have g := mul_le_mul_of_nonneg_right z.long (by linarith : 0 ≤ log k ^ 12)
  rw [←pow_succ'] at g
  norm_num at g
  linarith only [v,g,z.flags_bound]

theorem Window.sparse : benchmark k ≤ (thin k:ℝ) * log k ^ 6 := by
  have t := z.lp
  exact z.limit'.trans (by
    rw [pow_succ,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp z.thin_bounds.1) t.le)

theorem Window.cheap :
    LightBudget k (thin k) (weightCut k) (benchmark k) (regularTax k) := by
  have l := z.lp
  have h : 0 ≤ flagCap k (weightCut k) + 2 := by unfold flagCap; positivity
  have t : log k ^ 20 ≤ exp (regularTax k) := by
    rw [←Real.log_le_log_iff (by positivity) (exp_pos _),Real.log_pow,Real.log_exp,regularTax,slow]
    push_cast
    linarith only [log_nonneg z.l1]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul z.sparse z.flag_power h (by positivity))
    l.le).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _))

theorem Window.large_code : ExtraBudget k (arity k) (specialTax k) := by
  have l := z.lp
  have t : (cap k (arity k):ℝ) ≤ 2*((k:ℝ)+1)^(arity k) := by
    have q := one_le_pow₀ (n:=arity k) (by simp : (1:ℝ) ≤ (k:ℝ)+1)
    rw [cap]
    push_cast
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t
    (by positivity : 0 ≤ (k:ℝ)+1)) l.le) ?_
  rw [←Real.log_le_log_iff (by positivity) (exp_pos _),
    log_mul (by positivity) l.ne',log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_exp,specialTax]
  have g := log_later' z.pos z.l1
  have y := mul_le_mul z.arity_bounds.2 g (log_nonneg (by simp)) (by positivity)
  have f := log_le_sub_one_of_pos l
  have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  nlinarith only [y,g,f,b,z.l1]

theorem Window.rules : Rules k (arity k) (thin k) (broad k) (weightCut k)
    (benchmark k) (regularTax k) (specialTax k) :=
  ⟨z.scales,z.dp,z.l1,by unfold regularTax; linarith [slow_ge z.l1],
    by unfold specialTax; positivity,z.cheap,z.large_code⟩

end
end Erdos1189.Refined
