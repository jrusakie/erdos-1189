import Erdos1189.FcFund

/-! The cutoff term is negligible independently of the block geometry. -/
namespace Erdos1189.Fixed.Fi
open Filter

private theorem sq_two {i : ℕ} (h : 4 ≤ i) : i*i ≤ 2^i := by
  induction i, h using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    have h3 := Nat.mul_le_mul_right i (show 3 ≤ i by omega)
    rw [pow_succ, Nat.succ_mul, Nat.mul_succ]
    omega

theorem cutoff_small (L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L*cutoff k < k := by
  filter_upwards [eventually_ge_atTop (2^(L+4)), eventually_gt_atTop 0] with k lk p
  have lg : L+4 ≤ cutoff k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) p.ne').mpr lk
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : L < cutoff k)
    (by omega : 0 < cutoff k)) ((sq_two (by omega)).trans (Nat.pow_log_le_self _ p.ne'))

theorem slack_small (sm : ∀ L : ℕ, ∀ᶠ k : ℕ in atTop, L*Grid.threshold k < k)
    (L : ℕ) : ∀ᶠ k : ℕ in atTop,
    L * (Shell.stock k-k+64*Grid.threshold k+2+cutoff k) < k := by
  filter_upwards [Shell.small_deficit (4*L),sm (4*L*64),cutoff_small (4*L),
    eventually_gt_atTop (4*L*2)] with k h t b c
  rw [mul_assoc] at h b c
  rw [mul_assoc,mul_assoc] at t
  rw [mul_add,mul_add,mul_add]
  omega

end Erdos1189.Fixed.Fi
