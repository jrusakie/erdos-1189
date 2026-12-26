import Erdos1189.KmSupply
import Erdos1189.KaBuild
import Erdos1189.DlAux

/-! Margins for the number of types, register exclusions and leaf
load bound, at the same floor as the quantitative mesh. -/
namespace Erdos1189.Dense.Km.Large
open Finset Filter
open scoped Classical
noncomputable section

variable {d n s : ℕ} (h : Large d n)
include h

theorem wide (f : s ≤ 2^(600*d)) :
    8*d^3 * (s + (600*d)^2 + 2) < n := by
  have g := h.ge
  have p := h.pos
  have e : 24*d^3 < d^5 := calc
    _ < d^2*d^3 := Nat.mul_lt_mul_of_pos_right
        ((show 24 < d by omega).trans_le (Nat.le_self_pow (by decide) _)) (pow_pos p _)
    _ = d^5 := by rw [←pow_add]
  have z : 600*d ≤ d^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  let t := (d^5)^(600*d-1)
  have st : s ≤ t := calc
    _ ≤ 2^(600*d) := f
    _ ≤ d^(600*d) := Nat.pow_le_pow_left (by omega) _
    _ ≤ t := by unfold t; rw [←pow_mul]; exact Nat.pow_le_pow_right p (by omega)
  have q : d^4 ≤ t := by unfold t; rw [←pow_mul]; exact Nat.pow_le_pow_right p (by omega)
  have v : (600*d)^2 ≤ t :=
    (Nat.pow_le_pow_left z 2).trans (by rwa [←pow_mul])
  have b : d ≤ d^4 := Nat.le_self_pow (by decide) _
  apply lt_of_lt_of_le _ h.powers
  calc
    _ ≤ 8*d^3 * (3*t) := Nat.mul_le_mul_left _ (by omega)
    _ = 24*d^3*t := by ring
    _ < d^5*t := Nat.mul_lt_mul_of_pos_right e (by omega)
    _ = _ := by unfold t; rw [←pow_succ',Nat.sub_add_cancel (by omega)]

theorem prep (f : s ≤ 2^(600*d)) :
    600*d + s + 100 ≤ n ∧ 8*s ≤ n ∧ (600*d)^2 ≤ n ∧ d^3 ≤ n := by
  have g := h.ge
  have w := h.wide f
  have a : 1 ≤ d^3 := pow_pos h.pos _
  have y := Nat.le_mul_of_pos_left (s+(600*d)^2+2) (by omega : 0 < d^3)
  have v := Nat.le_mul_of_pos_right (d^3) (by omega : 0 < s+(600*d)^2+2)
  have t := Nat.le_self_pow (by decide : 2 ≠ 0) (600*d)
  rw [mul_assoc] at w
  omega

theorem load (f : s ≤ 2^(600*d)) :
    s * (50*(600*d))^(600*d) ≤ n := by
  refine (Nat.mul_le_mul_right _ f).trans ?_
  rw [←mul_pow]
  refine (Nat.pow_le_pow_left ?_ _).trans h.powers
  have d2 : 60000 * d ≤ d^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (le_trans (by decide) h.ge)
  exact (show 2*(50*(600*d)) ≤ d^2 by omega).trans (Nat.pow_le_pow_right h.pos (by decide))

end
end Erdos1189.Dense.Km.Large
