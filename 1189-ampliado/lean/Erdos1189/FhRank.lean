import Erdos1189.FhGrowth

/-! The gain on a quarter of the threshold pays for the whole support
count, including the polynomial overhead and the fixed shift. -/
namespace Erdos1189.Fixed
open Filter Grid

theorem middle_overhead (q M : ℕ) : ∀ᶠ k : ℕ in atTop,
    2^q * M * (Shell.stock k+2)^8 * 2^(64*Grid.threshold k) <
      ((2:ℕ)^512)^(Grid.threshold k/4-q) := by
  filter_upwards [eventually_ge_atTop 2,Shell.small_deficit 1,
    cutoff_large (512*q + M + 512),cutoff_small 10] with k p d l t
  have a : k < 2^(cutoff k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have s : Shell.stock k + 2 ≤ 2^(cutoff k+3) := by
    rw [show cutoff k+3 = cutoff k+1+2 by omega, pow_add _ _ 2]
    omega
  calc
    _ ≤ 2^q * 2^M * (2^(cutoff k+3))^8 * 2^(64*threshold k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left s _))
    _ = 2^(q+M+(cutoff k+3)*8+64*threshold k) := by
      rw [←pow_mul,←pow_add,←pow_add,←pow_add]
    _ < _ := by
      rw [←pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem mid_small (q M : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, Shell.stock k ≤ 4*j →
      3*j+Grid.threshold k ≤ 3*k → M*midCost k < (Shell.stock k-q).choose j := by
  obtain ⟨_, gap⟩ := Shell.bound_shift 0
  filter_upwards [gap, middle_overhead q M, shifted_gain q (2^512)] with k b h u
  intro j hj gj
  have pos : 0 < (Shell.stock k).choose k := Nat.choose_pos b.1
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^q))
  calc
    2^q * (M*midCost k) =
        (2^q * M * (Shell.stock k + 2)^8 * 2^(64*threshold k)) *
          (Shell.stock k).choose k := by unfold midCost; ac_rfl
    _ < _ := (Nat.mul_lt_mul_of_pos_right h pos).trans_le (u j hj gj)

end Erdos1189.Fixed
