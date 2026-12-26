import Erdos1189.HdBase

/-! A single rank shift beats any fixed constant. The remaining
shifts up to the edge pay for the fourth power and the full tail. -/
namespace Erdos1189.Sieved
open Finset Filter Grid
open scoped Classical

variable {U : Mask} {k q j : ℕ}

theorem level_small (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L * (level (Fixed.finalStock k) (k+q+1)).card <
      (level (Fixed.finalStock k) (k+q)).card := by
  filter_upwards [room_final,Shell.small_deficit (L*2),base_small q 0] with k r h b
  have pos : 0 < (level (Fixed.finalStock k) (k+q)).card := by simpa using b
  have e := down r (Nat.le_add_right k q)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
  rw [mul_left_comm k L]
  refine (Nat.mul_le_mul_left _ e).trans_lt ?_
  rw [←mul_assoc,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right h pos

namespace Hd

theorem decay (r : Room U k) (p : 0 < k) (s : 4*(U.card-k) ≤ k) (t : k ≤ j) (d : ℕ) :
    2^d * (level U (j+d)).card ≤ (level U j).card := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show j+(d+1) = j+d+1 from rfl,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (Hc.half r p s (by omega : k ≤ j+d))).trans ih

theorem edge_pay (r : Room U k) (p : 0 < k) (s : 4*(U.card-k) ≤ k)
    (b : q+2 ≤ Fixed.cutoff k) :
    k^4 * (layers U (Fixed.edge k)).card ≤ (level U (k+q+1)).card := by
  let d := 10 * Fixed.cutoff k - (q+1)
  have ks : k < 2^(Fixed.cutoff k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have powb : k^4 * 2 ≤ 2^d := calc
    _ ≤ (2^(Fixed.cutoff k+1))^4 * 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ks.le 4)
    _ = 2^((Fixed.cutoff k+1)*4+1) := by rw [←pow_mul,←pow_succ]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold d; omega)
  have high := decay r p s (by omega : k ≤ k+q+1) d
  rw [show k+q+1+d = Fixed.edge k by unfold d Fixed.edge; omega] at high
  have bound := layers_size r p s (show k ≤ Fixed.edge k from Nat.le_add_right ..)
  refine (Nat.mul_le_mul_left _ bound).trans ?_
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right _ powb).trans high

end Hd

theorem tall_small (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L * k^4 * (layers (Fixed.finalStock k) (Fixed.edge k)).card <
      (level (Fixed.finalStock k) (k+q)).card := by
  filter_upwards [room_final,Shell.small_deficit 4,eventually_ge_atTop (2^(q+2)),level_small q L]
    with k r s h a
  have p : 0 < k := by omega
  have b : q+2 ≤ Fixed.cutoff k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) p.ne').mpr h
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left L (Hd.edge_pay r p s.le b)).trans_lt a

end Erdos1189.Sieved
