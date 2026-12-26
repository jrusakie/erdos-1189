import Erdos1189.Cheap

/-! Relating the exact integer thresholds to the saving. -/
namespace Erdos1189.Grid
open Finset

theorem width_large {k b : ℕ} (h : 2^(b^4) ≤ k+2) : b ≤ width k := by
  apply le_trans _ (le_max_right ..)
  rw [Nat.le_sqrt',Nat.le_sqrt',← pow_mul]
  exact Nat.le_log_of_pow_le (by decide) h

theorem width_power {k : ℕ} (h : 2 < width k) : 2^((width k)^4) ≤ k+2 := by
  unfold width at h ⊢
  have p := lt_max_iff.mp h
  have q := p.resolve_left (lt_irrefl _)
  rw [max_eq_right q.le]
  apply Nat.pow_le_of_le_log (by omega)
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,Nat.le_sqrt'.symm,Nat.le_sqrt'.symm]

theorem width_small {k x : ℕ} (h : 2 < width k) (kx : k ≤ x) (hk : 3 ≤ k) :
    2^((width k)^4) ≤ x^2 :=
  (width_power h).trans (by nlinarith)

theorem factorial_fits {k x R : ℕ} (h : 2 < width k) (kx : k ≤ x) (hk : 3 ≤ k)
    (le : R ≤ width k) : R.factorial^2 ≤ x := by
  let b := width k
  have bm : b ≤ 2^b := Nat.lt_two_pow_self.le
  have bound : R.factorial ≤ 2^(b^2) := by
    refine (Nat.factorial_le le).trans ((Nat.factorial_le_pow b).trans ?_)
    rw [sq b, pow_mul]
    exact Nat.pow_le_pow_left bm _
  have fit : b^2 * 4 ≤ b^4 := by
    rw [show (4:ℕ) = 2^2 by decide, ← mul_pow]
    have aux : b*2 ≤ b^2 := by rw [sq]; exact Nat.mul_le_mul_left _ h.le
    exact (Nat.pow_le_pow_left aux 2).trans (by rw [← pow_mul]; norm_num)
  rw [← Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0),← pow_mul]
  apply (Nat.pow_le_pow_left bound (2*2)).trans
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) fit).trans (width_small h kx hk)

theorem limit_threshold {k : ℕ} (hk : 0 < k) : threshold k ≤ k := by
  unfold threshold
  have p : 2 ≤ width k := le_max_left ..
  have : 1 < (width k+1)^3 :=
    (show 1 < width k+1 by omega).trans_le (Nat.le_self_pow (by decide) _)
  have := Nat.div_lt_self hk this
  omega

theorem cut_saving {k x y : ℕ} (big : 2 < width k) (kx : k ≤ x) (hk : 3 ≤ k)
    (pos : 0 < y) (le : y ≤ width k) :
    y^(k/16) ≤ x^threshold k := by
  let b := width k
  have hb : 1 ≤ b := (by decide : 1 ≤ 2).trans big.le
  have h8 : (b+1)^3 ≤ b^3 * 8 := by
    rw [show (8:ℕ) = 2^3 by decide, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have one : y^((b+1)^3) ≤ x^16 := by
    calc
      _ ≤ (2^b)^((b+1)^3) := Nat.pow_le_pow_left (le.trans Nat.lt_two_pow_self.le) _
      _ ≤ (2^(b^4))^8 := by
        rw [← pow_mul,← pow_mul,pow_succ' b 3, mul_assoc]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h8)
      _ ≤ (x^2)^8 := Nat.pow_le_pow_left (width_small big kx hk) _
      _ = _ := by rw [← pow_mul]
  have sb : k ≤ (b+1)^3*threshold k := by
    unfold threshold
    rw [mul_comm,add_comm]
    exact ((Nat.div_lt_iff_lt_mul (by positivity : 0 < (b+1)^3)).mp
      (Nat.lt_succ_self _)).le
  apply (Nat.pow_le_pow_iff_left (by decide : (16:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul, mul_comm (threshold k)]
  calc
    _ ≤ y^((b+1)^3*threshold k) := Nat.pow_le_pow_right pos
      ((Nat.div_mul_le_self k 16).trans sb)
    _ ≤ x^(16*threshold k) := by rw [pow_mul,pow_mul]; exact Nat.pow_le_pow_left one _

end Erdos1189.Grid
