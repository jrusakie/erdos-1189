import Erdos1189.FbSize
import Erdos1189.Savings

/-! Scale comparisons for fixed-list visits. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical

theorem wide_of_power {k y : ℕ} (hy : 2 ≤ y) (hw : y^66 ≤ width k) :
    2 < width k ∧ y ≤ width k := by
  have cmp : 2^2 ≤ y^66 := (Nat.pow_le_pow_left hy _).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  exact ⟨(by decide : 2 < 2^2).trans_le (cmp.trans hw),
    (Nat.le_self_pow (by decide : (66:ℕ) ≠ 0) y).trans hw⟩

theorem width_le_box {k : ℕ} (hk : 5 ≤ k) (big : 2 < width k) : width k ≤ 4*k := by
  have m : (width k)^4 ≤ k+2 := Nat.lt_two_pow_self.le.trans (width_power big)
  exact (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans (m.trans (by omega))

theorem error_exp_le {k : ℕ} (big : 2 < width k) :
    4*((4*k / (64 * threshold k) + width k) * (2*(threshold k - 1))) ≤ k := by
  let b := width k
  let t := threshold k
  let n := 4*k / (64*t)
  have h1 : 16*(n*(t-1)) ≤ k := by
    have m : n*(64*t) ≤ 4*k := Nat.div_mul_le_self ..
    rw [mul_left_comm n] at m
    have u := Nat.mul_le_mul_left n (Nat.sub_le t 1)
    omega
  have h2 : 16*(b*(t-1)) ≤ k := by
    have u : 16*b ≤ (b+1)^3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 4 ≤ b+1 by unfold b; omega) 2)
        (Nat.le_succ _)
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ u).trans ?_
    change (b+1)^3 * (1 + k / (b+1)^3 - 1) ≤ k
    rw [Nat.add_sub_cancel_left]
    exact Nat.mul_div_le ..
  change 4*((n+b)*(2*(t-1))) ≤ k
  rw [mul_left_comm (n+b), add_mul]
  omega

private theorem pieces_power_le (k : ℕ) :
    4*k / (64 * threshold k) ≤ (width k+1)^3 := by
  let b := (width k+1)^3
  have hb : 0 < b := pow_pos (Nat.succ_pos _) _
  have lt : k < threshold k * b := by
    unfold threshold
    change k < (1+k/b)*b
    rw [add_comm, ← Nat.div_lt_iff_lt_mul hb]
    exact Nat.lt_succ_self _
  apply Nat.le_of_lt_succ
  change 4*k/(64*threshold k) < b+1
  apply (Nat.div_lt_iff_lt_mul (batch_pos k)).mpr
  rw [mul_left_comm (b+1), mul_comm (b+1), mul_add, mul_one]
  omega

theorem key_exp_le {k : ℕ} {D : Mask} (hk : 5 ≤ k) (big : 2 < width k)
    (sub : D ⊆ Icc 1 (4*k)) :
    width k * (pieces k D).card ≤ 20*k := by
  let b := width k
  have hb : 0 < b := by unfold b; omega
  have m : b^4 ≤ k+2 := Nat.lt_two_pow_self.le.trans (width_power big)
  have u : b*b ≤ b^4 := by
    rw [← sq]
    exact Nat.pow_le_pow_right hb (by decide)
  have r : b * (b+1)^3 ≤ 8*b^4 := by
    have le : b+1 ≤ 2*b := by omega
    refine (Nat.mul_le_mul_left b (Nat.pow_le_pow_left le 3)).trans ?_
    rw [mul_pow, mul_left_comm, ← pow_succ']
    exact le_rfl
  refine (Nat.mul_le_mul_left _ (pieces_card_le sub)).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.add_le_add (pieces_power_le k) le_rfl)).trans ?_
  change b * ((b+1)^3 + b) ≤ 20*k
  rw [mul_add]
  omega

private theorem square_le (n : ℕ) : n^2 ≤ 4 * 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ 2]
    by_cases h : 3 ≤ n
    · nlinarith
    · rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> norm_num

theorem edge_pow {k : ℕ} (hk : 5 ≤ k) :
    (4*k)^edge k ≤ 2^(70*k) * (4*k)^k := by
  let n := cutoff k
  have a : 2^n ≤ k := Nat.pow_log_le_self _ (by omega)
  have b : n ≤ k := Nat.lt_two_pow_self.le.trans a
  have m : n^2 ≤ 4*k := (square_le n).trans (Nat.mul_le_mul_left _ a)
  have u : 4*k ≤ 2^(n+3) := by
    rw [show n+3 = n+1+2 by omega, pow_add _ _ 2, mul_comm (2^(n+1))]
    exact Nat.mul_le_mul_left 4 (Nat.lt_pow_succ_log_self (by decide) k).le
  change (4*k)^(k + 10*n) ≤ _
  rw [add_comm k, pow_add]
  refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left u _).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

end Erdos1189.Fixed
