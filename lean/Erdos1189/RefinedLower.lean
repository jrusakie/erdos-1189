import Erdos1189.BalanceCost
/-! An explicit finite lower bound in terms of the exact fractional area. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
theorem radius_one (h : 0 < k) : 1 ≤ radius k :=
  (unit_min (greedy_prime h le_rfl)).trans (fee_bound h le_rfl)

theorem log_later (u : Fast k) : Real.log ((k:ℝ)+1) ≤ 2*Real.log k := by
  have t := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have w : (1:ℝ) ≤ k := by exact_mod_cast u.1
  have r := Real.log_le_log (by positivity) (show (k:ℝ)+1 ≤ 2*k by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at r
  linarith only [r,t,u.2.1]

theorem trim_upper (u : Fast k) : (trim k : ℝ) ≤ 2 * radius k * Real.log k :=
  le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) ((span_bound u.1).trans
    (by linarith only [mul_le_mul_of_nonneg_left (log_later u) (radius_pos u.1).le]))

theorem radius_twice (u : Fast k) :
    radius k ≤ radius k * Real.log k ∧ radius k * Real.log k ≤ radius k * (Real.log k)^2 := by
  refine ⟨le_mul_of_one_le_right (radius_pos u.1).le u.2.1,?_⟩
  exact mul_le_mul_of_nonneg_left (by nlinarith [u.2.1]) (radius_pos u.1).le

theorem allowance_bound (u : Fast k) :
    allowance k (trim k) ≤ 14 * radius k * (Real.log k)^2 := by
  have h := u.2.1
  have d := radius_pos u.1
  have g : 0 < (k:ℝ) := Nat.cast_pos.mpr u.1
  have w : (bill (greedy k) (trim k):ℝ) * (2/k) ≤ 2 := by
    have q : (size0 k:ℝ) ≤ k := Nat.cast_le.mpr ((Nat.le_add_right _ _).trans u.remaining.1)
    exact (mul_le_mul_of_nonneg_right q (by positivity)).trans_eq (mul_div_cancel₀ _ g.ne')
  have y := mul_le_mul_of_nonneg_left
    (min_le_right (stock (greedy k) (trim k)) (4*Real.log k))
    (show 0 ≤ 2 * Real.log k * radius k by positivity)
  have t := mul_le_mul_of_nonneg_right (trim_upper u)
    (show 0 ≤ 1 + Real.log k by positivity)
  unfold allowance buffer
  linarith only [w,y,t,radius_one u.1,(radius_twice u).1,(radius_twice u).2]

theorem refined_lower (u : Fast k) :
    J k - paidOrder (greedy k) (span k) - 25 * radius k * (Real.log k)^2 ≤
      Real.log (irreducibleCount k : ℝ) := by
  have e := dropped u
  change _ ≤ gain k (trim k) + ((k:ℝ)-size0 k) * value0 k + _ at e
  have x : value0 k ≤ 2 * radius k * Real.log k := (stock_bound _ _).trans (trim_upper u)
  have y := spend u
  unfold proceeds at y
  have p := Real.log_nonneg (by simp : (1:ℝ) ≤ (k:ℝ)+1)
  have f := mul_le_mul_of_nonneg_right u.remaining.2 p
  have t := mul_le_mul_of_nonneg_left (log_later u) (radius_pos u.1).le
  linarith only [x,y,e,p,f,t,allowance_bound u,(radius_twice u).1,(radius_twice u).2]

end
end Erdos1189.Refined
