import Erdos1189.KxRare

/-! Any fixed polynomial cost is allowed on the wide and exceptional
families, and on preprocessing. These are counts of sets, not machine
instructions. -/
namespace Erdos1189.Sieved.Exterior
open Finset Filter Grid Shell Fixed
open scoped Classical
noncomputable section

def special (k : ℕ) := 1 + (wide k).card + (exceptional k).card

theorem special_bound : ∀ᶠ k : ℕ in atTop,
    special k ≤ 28*k^4 + 25*k^4 * (wide k).card := by
  filter_upwards [rare,eventually_ge_atTop 1] with k h p
  have b : k ≤ k^4 := Nat.le_self_pow (by decide) _
  have f := Nat.mul_le_mul_right (wide k).card b
  have t := Nat.le_mul_of_pos_left (wide k).card p
  rw [mul_left_comm k 2] at h
  rw [special,mul_assoc 25]
  omega

theorem negligible (a q m L : ℕ) : ∀ᶠ k : ℕ in atTop,
    L * k^a * special k < (live (finalStock k) (k+q) m).card := by
  filter_upwards [special_bound,negligible_failed a q m L] with k f e
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ f) e

theorem charged (B a q m L : ℕ) : ∀ᶠ k : ℕ in atTop,
    Real.log k ^ B * ((L * (k^a * special k):ℕ):ℝ) <
      (live (finalStock k) (k+q) m).card := by
  filter_upwards [negligible (B+a) q m L,eventually_ge_atTop 1] with k f p
  have kp : (1:ℝ) ≤ k := by exact_mod_cast p
  have kl := Real.log_nonneg kp
  have u := (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le kp)).trans (sub_le_self _ zero_le_one)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ kl u B)
    (Nat.cast_nonneg _)) ?_
  rw [pow_add,mul_assoc L,mul_assoc,mul_left_comm L] at f
  exact_mod_cast f

end
end Erdos1189.Sieved.Exterior
