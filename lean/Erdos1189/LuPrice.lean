import Erdos1189.LuReach

/-! The interval bounding a possible transversal can depend on the
comparison parameters. It is independent of every running input. -/
namespace Erdos1189.Sieved.Meter.Census
open Finset Filter Real Grid Fixed
open scoped Classical
noncomputable section

theorem shadow_live (B q m : ℕ) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ L : ℕ, ∀ᶠ k : ℕ in atTop,
      log k ^ B * ((L * (shadow k b).card:ℕ):ℝ) <
        (live (finalStock k) (k+q) m).card := by
  obtain ⟨r,C,c⟩ := live_compare q m
  obtain ⟨d,h⟩ := Logarithmic.paid Rate.realize B
  obtain ⟨b,v,u⟩ := shadow_small (r+d)
  refine ⟨b,v,fun L => ?_⟩
  filter_upwards [h,u (C*L),c,eventually_ge_atTop 2] with k a e f t
  have pos := log_pos (show (1:ℝ) < k by exact_mod_cast t)
  rw [←add_assoc] at e
  have p := lt_of_lt_of_le (mul_lt_mul_of_pos_left (Nat.cast_lt (α:=ℝ) |>.mpr e)
    (pow_pos pos B)) (a (k+r) (Nat.le_add_right ..))
  have g := p.trans_le (Nat.cast_le (α:=ℝ) |>.mpr f)
  rw [mul_assoc C L,Nat.cast_mul C,mul_left_comm _ (C:ℝ),Nat.cast_mul C] at g
  exact lt_of_mul_lt_mul_left g (Nat.cast_nonneg C)

theorem failed_live (B q m L : ℕ) :
    ∀ᶠ k : ℕ in atTop, log k ^ B * ((L * (25*k^2 * (Meter.search k).1.2):ℕ):ℝ) <
      (live (finalStock k) (k+q) m).card := by
  filter_upwards [Pruned.failed_saving (B+2) q m (L*25),eventually_ge_atTop 2] with k f t
  rw [Meter.same]
  have a : log k ≤ (k:ℝ) := log_le_self (by positivity)
  have p := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p a B)
    (Nat.cast_nonneg _))
  have g : (((L*25)*(k^(B+2))*(Pruned.search k).2:ℕ):ℝ) <
      (live (finalStock k) (k+q) m).card := Nat.cast_lt.mpr f
  push_cast at g ⊢
  rw [pow_add] at g
  convert g using 1
  ring

end
end Erdos1189.Sieved.Meter.Census
