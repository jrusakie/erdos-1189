import Erdos1189.FcFund

/-! The two exceptional families stay small after the polynomial
overhead in the support count. Three extra powers of two per cutoff
step are available beyond the six absorbed by the overhead. -/
namespace Erdos1189.Fixed.Fg
open Fc

variable {k q n i : ℕ}

theorem upper_six (gap : k+q ≤ n) (h : 2*n ≤ 3*k) (hq : q+2 ≤ cutoff k) :
    k^6 * n.choose (above k) ≤ (n-q).choose k := by
  let s := 9 * cutoff k - q
  have ks : k < 2^(cutoff k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have powb : 2^q * k^6 ≤ 2^s := calc
    _ ≤ 2^q * (2^(cutoff k+1))^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ks.le 6)
    _ = 2^(q+(cutoff k+1)*6) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold s; omega)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < (2:ℕ)) q)
  rw [←mul_assoc]
  have big := decay s (by omega : 2*n ≤ 3*(k+q))
  rw [show k+q+s = above k by unfold s above; omega] at big
  exact (Nat.mul_le_mul_right _ powb).trans (big.trans (tilt q gap h))

theorem poly (d : ℕ) (gap : k+q+d ≤ n) : k^d ≤ d.factorial*(n-q).choose k := calc
  _ ≤ (k+d+1-d)^d := Nat.pow_le_pow_left (by omega) _
  _ ≤ (k+d).descFactorial d := Nat.pow_sub_le_descFactorial _ _
  _ = d.factorial * (k+d).choose d := Nat.descFactorial_eq_factorial_mul_choose _ _
  _ = d.factorial * (k+d).choose k := by
    rw [← Nat.choose_symm (show k ≤ k+d by omega),show k+d-k = d by omega]
  _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))

theorem exceptional (p : 0 < k) (gap : k+q+7 ≤ n) (h : 2*n ≤ 3*k) (hq : q+2 ≤ cutoff k) :
    (n+2)^6 * (2^cutoff k + 2*n.choose (above k)) ≤
      (4^6 * (Nat.factorial 7 + 2)) * (n-q).choose k := by
  have s := upper_six (by omega : k+q ≤ n) h hq
  have g : 2^cutoff k ≤ k := Nat.pow_log_le_self _ p.ne'
  calc
    _ ≤ (4*k)^6 * (k + 2*n.choose (above k)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.add_le_add_right g _)
    _ = 4^6 * (k^7 + 2*(k^6 * n.choose (above k))) := by
      rw [mul_pow,mul_assoc,mul_add,←pow_succ,mul_left_comm (k^6)]
    _ ≤ 4^6 * (Nat.factorial 7 * (n-q).choose k + 2 * (n-q).choose k) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (poly 7 gap) (Nat.mul_le_mul_left _ s))
    _ = _ := by rw [←add_mul,←mul_assoc]

theorem rank_mono (e : i ≤ k) (h : n ≤ 2*i) : n.choose k ≤ n.choose i := by
  induction k, e using Nat.le_induction with
  | base => exact le_rfl
  | succ k le ih =>
    refine le_trans ?_ ih
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)

end Erdos1189.Fixed.Fg
