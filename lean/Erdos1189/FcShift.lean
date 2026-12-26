import Erdos1189.FcBank

/-! To pay the exceptional ranks, first move along the diagonal by
Pascal's formula, then along a row by the geometric estimate. -/
namespace Erdos1189.Fixed.Fc

variable {n k q : ℕ}

theorem tilt (q : ℕ) (gap : k+q ≤ n) (h : 2*n ≤ 3*k) :
    n.choose (k+q) ≤ 2^q * (n-q).choose k := by
  induction q generalizing n with
  | zero => simp
  | succ q ih =>
    cases n with
    | zero => omega
    | succ d =>
      have recu := ih (n:=d) (by omega) (by omega)
      have drop := Shell.rank_drop (by omega : 2*d ≤ 3*(k+q))
      rw [show k+(q+1) = k+q+1 from rfl, Nat.choose_succ_succ',pow_succ',mul_assoc,
        show d+1-(q+1) = d-q by omega]
      omega

theorem decay (s : ℕ) (h : 2*n ≤ 3*k) : 2^s * n.choose (k+s) ≤ n.choose k := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show k+(s+1) = k+s+1 from rfl,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (Shell.rank_drop (by omega : 2*n ≤ 3*(k+s)))).trans ih

theorem tall_small (gap : k+q ≤ n) (h : 2*n ≤ 3*k) (hq : q+1 ≤ cutoff k) :
    k^2 * n.choose (above k) ≤ (n-q).choose k := by
  let s := 9 * cutoff k - q
  have ks : k < 2^(cutoff k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have powb : 2^q * k^2 ≤ 2^s := calc
    _ ≤ 2^q * (2^(cutoff k+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ks.le 2)
    _ = 2^(q+(cutoff k+1)*2) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold s; omega)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < (2:ℕ)) q)
  rw [←mul_assoc]
  have big := decay s (by omega : 2*n ≤ 3*(k+q))
  rw [show k+q+s = above k by unfold s above; omega] at big
  exact (Nat.mul_le_mul_right _ powb).trans (big.trans (tilt q gap h))

theorem cubic (gap : k+q+3 ≤ n) : k^3 ≤ 6*(n-q).choose k := calc
  _ ≤ (k+3+1-3)^3 := Nat.pow_le_pow_left (by omega) _
  _ ≤ (k+3).descFactorial 3 := Nat.pow_sub_le_descFactorial _ _
  _ = 6 * (k+3).choose 3 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 3 = 6 by decide]
  _ = 6 * (k+3).choose k := by
    rw [← Nat.choose_symm (show k ≤ k+3 by omega),show k+3-k = 3 by omega]
  _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))

end Erdos1189.Fixed.Fc
