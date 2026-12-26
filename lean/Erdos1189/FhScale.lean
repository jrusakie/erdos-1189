import Erdos1189.FdData
import Erdos1189.Scales

/-! Scale separation in natural numbers for the fixed-list scan. -/
namespace Erdos1189.Fixed
open Filter Grid

theorem threshold_small (L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L * Grid.threshold k < k := by
  filter_upwards [eventually_gt_atTop (2*L), eventually_ge_atTop (2^((2*L)^4))]
    with k hk hb
  have hw : 2*L ≤ width k := width_large (hb.trans (Nat.le_add_right ..))
  let p := (width k+1)^3
  have h : 2*L ≤ p := (hw.trans (Nat.le_succ _)).trans (Nat.le_self_pow (by decide) _)
  have m : 2*L*(k/p) ≤ k := (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le ..)
  change L*(1+k/p) < k
  rw [mul_add,mul_one]
  rw [mul_assoc] at m
  omega

private theorem cube_bound (n : ℕ) : n^3 ≤ 8*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h : 4 ≤ n
    · have step := Nat.pow_le_pow_left (show 4*(n+1) ≤ 5*n by omega) 3
      rw [mul_pow, mul_pow] at step
      rw [pow_succ 2]
      norm_num at step
      omega
    · rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with
        rfl | rfl | rfl | rfl <;> norm_num

theorem width_cutoff {k : ℕ} (big : 2 < width k) (p : 2 ≤ k) :
    (width k + 1)^3 ≤ 16 * cutoff k := by
  let n := cutoff k
  have a : k < 2^(n+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have g : k+2 < 2^(n+2) := by
    rw [pow_succ 2 (n+1)]
    omega
  have pw := (width_power big).trans_lt g
  have t : (width k)^4 < n+2 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp pw
  have hn : 1 ≤ n := Nat.le_log_of_pow_le (by decide) p
  have b := Nat.pow_le_pow_left (show width k+1 ≤ 2*width k by omega) 3
  rw [mul_pow] at b
  have l : (width k)^3 ≤ (width k)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  change _ ≤ 16*n
  omega

theorem cutoff_small (L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L * cutoff k < Grid.threshold k := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2^(3^4)),
    eventually_ge_atTop (2^(128*L))] with k hk hb nl
  have big : 3 ≤ width k := width_large (hb.trans (Nat.le_add_right ..))
  let n := cutoff k
  have nL : 128*L ≤ n := Nat.le_log_of_pow_le (by decide) nl
  have cub : n^3 ≤ 8*k := (cube_bound n).trans
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega)))
  have cap : (L*n)*(16*n) ≤ k := by
    have h := (Nat.mul_le_mul_right (n^2) nL).trans
      ((show n*n^2 = n^3 by rw [←pow_succ']).le.trans cub)
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
    rw [show 8*(L*n*(16*n)) = 128*L*n^2 by ring]
    exact h
  have j := (Nat.mul_le_mul_left (L*n) (width_cutoff big hk)).trans cap
  have d := (Nat.le_div_iff_mul_le (show 0 < (width k+1)^3 by positivity)).mpr j
  change L*n < 1+k/(width k+1)^3
  rw [add_comm]
  exact Nat.lt_succ_of_le d

end Erdos1189.Fixed
