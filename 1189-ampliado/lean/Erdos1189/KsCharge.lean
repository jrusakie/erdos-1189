import Erdos1189.KsShift

/-! No change in the charge or the denominator. The offset d
is chosen within this proof and never supplied to either search. -/
namespace Erdos1189.Sieved.Logarithmic
open Finset Filter Real Grid Fixed Erdos1189.Dense
open scoped Classical
noncomputable section

theorem stable (w : Km.Reaches) (B q L : ℕ) : ∀ᶠ k : ℕ in atTop,
    log k ^ B * ((L * (Sieved.search k).2:ℕ):ℝ) <
      (level (finalStock k) (k+q)).card := by
  obtain ⟨d,h⟩ := paid w B
  filter_upwards [h,Sieved.stable_saving (q+d) L,eventually_ge_atTop 2] with k e r t
  have pos := log_pos (show (1:ℝ) < k by exact_mod_cast t)
  rw [←add_assoc] at r
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (Nat.cast_lt (α:=ℝ) |>.mpr r)
    (pow_pos pos B)) (e (k+q) (Nat.le_add_right ..))

theorem winning (w : Km.Reaches) (B q m L : ℕ) : ∀ᶠ k : ℕ in atTop,
    log k ^ B * ((L * (Sieved.search k).2:ℕ):ℝ) <
      (live (finalStock k) (k+q) m).card := by
  obtain ⟨r,C,c⟩ := live_compare q m
  filter_upwards [c,stable w B r (C*L)] with k b t
  have h := t.trans_le (Nat.cast_le (α:=ℝ) |>.mpr b)
  rw [mul_assoc C L,Nat.cast_mul C,mul_left_comm _ (C:ℝ),Nat.cast_mul C] at h
  exact lt_of_mul_lt_mul_left h (Nat.cast_nonneg C)

theorem pruned (w : Km.Reaches) (B q m L : ℕ) : ∀ᶠ k : ℕ in atTop,
    log k ^ B * ((L * (Pruned.search k).1.2:ℕ):ℝ) <
      (live (finalStock k) (k+q) m).card := by
  filter_upwards [winning w B q m L,eventually_ge_atTop 1] with k e h
  have pos := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast h)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.mul_le_mul_left _ (Pruned.search_le k).2)) (pow_nonneg pos B)) e

end
end Erdos1189.Sieved.Logarithmic
