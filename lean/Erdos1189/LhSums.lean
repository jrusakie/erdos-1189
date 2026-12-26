import Erdos1189.LhBounds

/-! Quadratic moment of the number of small divisors and total
reciprocal price over all rows. All sums are finite. -/
namespace Erdos1189.Sieved.Meter.Spare
open Finset
open scoped Classical
noncomputable section

namespace Lh

private theorem double_count (d Y : ℕ) :
    ((low d Y).card:ℝ)^2 =
      ∑ a ∈ Icc 1 Y, ∑ b ∈ Icc 1 Y, if Nat.lcm a b ∣ d then (1:ℝ) else 0 := by
  have e : ((low d Y).card:ℝ) = ∑ a ∈ Icc 1 Y, if a ∣ d then (1:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,low]
  rw [e,sq,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases u : a ∣ d <;> by_cases v : b ∣ d <;> simp [Nat.lcm_dvd_iff,u,v]

private theorem weighted (X h g : ℕ) :
    (∑ d ∈ Icc 1 X, if h*g ∣ d then (1:ℝ)/g else 0) ≤
      (X:ℝ) * (h:ℝ)⁻¹ * ((g:ℝ)⁻¹*(g:ℝ)⁻¹) := by
  have t := mul_le_mul_of_nonneg_right (multiples X (h*g))
    (show 0 ≤ (g:ℝ)⁻¹ by positivity)
  rw [sum_mul,Nat.cast_mul,mul_inv] at t
  refine le_trans ?_ (t.trans_eq (by ring))
  exact sum_le_sum fun d _ => by split <;> simp [one_div]

end Lh

theorem moment (X Y n : ℕ) (s : Y ≤ 2^n) :
    (∑ d ∈ Icc 1 X, (low d Y).card^2) ≤ X*(n+1)^3 := by
  apply (Nat.cast_le (α:=ℝ)).mp
  simp only [Nat.cast_sum,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Lh.double_count]
  calc
    _ = ∑ a ∈ Icc 1 Y, ∑ b ∈ Icc 1 Y, ∑ d ∈ Icc 1 X,
          if Nat.lcm a b ∣ d then (1:ℝ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ a ∈ Icc 1 Y, ∑ b ∈ Icc 1 Y, (X:ℝ)*((Nat.lcm a b:ℕ):ℝ)⁻¹ :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => Lh.multiples _ _
    _ ≤ _ := by
      simp only [←mul_sum]
      exact mul_le_mul_of_nonneg_left ((Lh.lcm_sum Y).trans
        (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (Lh.harmonic s) 3))
        (Nat.cast_nonneg X)

theorem fee_total (X H B n : ℕ) (p : 0 < B) (s : H ≤ 2^n) :
    (∑ d ∈ Icc 1 X, fee d H B) ≤ (X:ℝ) * (n+1) / B := by
  calc
    _ ≤ ∑ d ∈ Icc 1 X, ∑ h ∈ Icc 1 H, ∑ g ∈ Ioc B X,
          if h*g ∣ d then (1:ℝ)/g else 0 := by
      unfold fee
      refine sum_le_sum fun d hd => sum_le_sum fun h _ => ?_
      refine sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (mem_Icc.mp hd).2) ?_
      intro g _ _
      split <;> positivity
    _ = ∑ h ∈ Icc 1 H, ∑ g ∈ Ioc B X, ∑ d ∈ Icc 1 X,
          if h*g ∣ d then (1:ℝ)/g else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ h ∈ Icc 1 H, ∑ g ∈ Ioc B X,
          (X:ℝ)*(h:ℝ)⁻¹*((g:ℝ)⁻¹*(g:ℝ)⁻¹) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => Lh.weighted _ _ _
    _ ≤ _ := by
      simp only [←mul_sum,←sum_mul]
      rw [div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Lh.harmonic s) (Nat.cast_nonneg X))
        (Lh.square_tail p X) (sum_nonneg fun _ _ => by positivity) (by positivity)

end
end Erdos1189.Sieved.Meter.Spare
