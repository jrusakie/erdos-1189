import Erdos1189.KmMass

/-! Arithmetic slack at the height floor. All estimates are uniform above it. -/
namespace Erdos1189.Dense.Km
open Finset Filter Real
open scoped Classical
noncomputable section

structure Large (d n : ℕ) : Prop where
  ge : 100000 ≤ d
  big : 2^(d^1000) ≤ n

def delta (d : ℕ) : ℝ := ((d:ℝ)^3)⁻¹

variable {d n : ℕ}

namespace Large
variable (h : Large d n)
include h

theorem pos : 0 < d := lt_of_lt_of_le (by decide) h.ge

theorem rpos : (0:ℝ) < d := Nat.cast_pos.mpr h.pos

theorem moderate : 2^(d^5) ≤ n := by
  have t {m : ℕ} (hm : 5 ≤ m) (e : 2^(d^m) ≤ n) : 2^(d^5) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right h.pos hm)).trans e
  exact t (by decide : 5 ≤ 1000) h.big

theorem nlarge : 2 ≤ n :=
  (Nat.le_self_pow (pow_pos h.pos 5).ne' 2).trans h.moderate

theorem log_bound : 20000 * (d:ℝ)^4 ≤ log n := by
  have t : 40000 * d^4 ≤ d^5 := calc
    _ ≤ d * d^4 := Nat.mul_le_mul_right _ (le_trans (by decide) h.ge)
    _ = d^5 := (pow_succ' d 4).symm
  have w : (40000:ℝ)*d^4 ≤ ((d^5:ℕ):ℝ) := by exact_mod_cast t
  linarith only [log_floor h.moderate,w]

theorem powers : (d^5)^(600*d) ≤ n := by
  have e : d*5*(600*d) ≤ d^3 := calc
    _ = 3000*d^2 := by ring
    _ ≤ d*d^2 := Nat.mul_le_mul_right _ (le_trans (by decide) h.ge)
    _ = d^3 := (pow_succ' d 2).symm
  refine le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _) ?_
  rw [←pow_mul,←pow_mul,←mul_assoc]
  exact (Nat.pow_le_pow_right (by decide) (e.trans (Nat.pow_le_pow_right h.pos (by decide : 3 ≤ 5)))).trans h.moderate

theorem cast_bound : (301:ℝ)*d^7 ≤ n := by
  have e : 301*d^7 ≤ n := calc
    _ ≤ d*d^7 := Nat.mul_le_mul_right _ (le_trans (by decide) h.ge)
    _ = d^8 := (pow_succ' d 7).symm
    _ ≤ (d^5)^(600*d) := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right h.pos (by have := h.pos; omega)
    _ ≤ _ := h.powers
  exact_mod_cast e

theorem overhead : d * (7+2^(600*d)*2) ≤ n := by
  have e : 7+2^(600*d)*2 ≤ 2^(600*d+4) := by
    rw [pow_add]
    have := pow_pos (by decide : 0 < (2:ℕ)) (600*d)
    omega
  have t : d+(600*d+4) ≤ d^2 := calc
    _ ≤ 605*d := by have := h.pos; omega
    _ ≤ d*d := Nat.mul_le_mul_right _ (le_trans (by decide) h.ge)
    _ = d^2 := (sq d).symm
  refine (Nat.mul_le_mul Nat.lt_two_pow_self.le e).trans ?_
  rw [←pow_add]
  exact (Nat.pow_le_pow_right (by decide) (t.trans (Nat.pow_le_pow_right h.pos (by decide : 2 ≤ 5)))).trans h.moderate

theorem delta_small : delta d ≤ 1/100 := by
  have e : 100 ≤ d^3 := (show 100 ≤ d from le_trans (by decide) h.ge).trans
    (Nat.le_self_pow (by decide) d)
  rw [delta,one_div]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast e)

end Large

theorem delta_nn (d : ℕ) : 0 ≤ delta d := by unfold delta; positivity

theorem bernoulli {x : ℝ} (_h : 0 ≤ x) (t : x ≤ 1) (j : ℕ) :
    1-(j:ℝ)*x ≤ (1-x)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr t))
    linarith only [show 0 ≤ (j:ℝ)*x^2 by positivity]

end
end Erdos1189.Dense.Km
