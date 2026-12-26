import Erdos1189.KmData
import Erdos1189.DmBand
import Mathlib.Tactic.FieldSimp

/-! A uniform error for all the prime intervals used at this scale. -/
namespace Erdos1189.Dense.Km
open Finset Filter Real
open scoped Classical
noncomputable section

variable {n i j : ℕ}

theorem log_two_lower : 1/2 ≤ log 2 := by
  have t := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at t
  linarith

theorem interval_error (hi : 1 < i) (hij : i ≤ j) :
    |sliceSum i j - log (log j / log i)| ≤ 42 * (log i)⁻¹ := by
  have v : (1:ℝ) < i := by exact_mod_cast hi
  have t := log_pos v
  have p := log_pos (by exact_mod_cast hi.trans_le hij : (1:ℝ)<j)
  have w : (i:ℝ)⁻¹ ≤ (log i)⁻¹ :=
    inv_anti₀ t ((log_le_sub_one_of_pos (by linarith : 0 < (i:ℝ))).trans (sub_le_self _ zero_le_one))
  rw [sliceSum_eq hij,log_div p.ne' t.ne']
  exact (inverse_error hi hij).trans (by linarith only [w])

theorem power_error (hn : 2 ≤ n) (hi : 0 < i) (hij : i ≤ j) :
    |sliceSum (n^i) (n^j) - log ((j:ℝ)/i)| ≤ 42 * (log ((n^i:ℕ):ℝ))⁻¹ := by
  have v : 1 < n^i := lt_of_lt_of_le hn (Nat.le_self_pow hi.ne' _)
  have t : 0 < log n := log_pos (by exact_mod_cast (show 1 < n from hn))
  have e : log ((n^j:ℕ):ℝ) / log ((n^i:ℕ):ℝ) = (j:ℝ)/i := by
    simp only [Nat.cast_pow,log_pow]
    field_simp
  rw [←e]
  exact interval_error v (Nat.pow_le_pow_right (by omega) hij)

theorem log_floor (hn : 2^i ≤ n) : (i:ℝ)/2 ≤ log n := by
  have t : (2:ℝ)^i ≤ n := by exact_mod_cast hn
  have e := log_le_log (by positivity) t
  rw [log_pow] at e
  linarith only [e,mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg i)]

end
end Erdos1189.Dense.Km
