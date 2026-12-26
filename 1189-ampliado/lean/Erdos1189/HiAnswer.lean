import Erdos1189.HiBound
import Erdos1189.HdSmall
import Erdos1189.HfLive

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

open Filter

/-! Compare the actual search with lists surviving the simultaneous
prime multiplicity test, including lists known to win but containing
no winner of any given bounded size. None is needed as input. -/

theorem stable_saving (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      L * (search k).2 < (level (finalStock k) (k+q)).card := by
  obtain ⟨C,c⟩ := search_bound q
  filter_upwards [c,base_small q (3*L*28),level_small q (3*L*2*C),
    tall_small q (3*L*25)] with k b a d e
  have t := Nat.mul_le_mul_left (3*L) b
  rw [mul_add,mul_add,←mul_assoc (3*L) 28,←mul_assoc (3*L) 2,
    ←mul_assoc (3*L*2) C,←mul_assoc (3*L) (25*k^4),←mul_assoc (3*L) 25,
    mul_assoc 3 L (search k).2] at t
  omega

theorem live_saving (q m L : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      L * (search k).2 < (live (finalStock k) (k+q) m).card := by
  obtain ⟨r,C,c⟩ := live_compare q m
  filter_upwards [c, stable_saving r (C*L)] with k b t
  rw [mul_assoc] at t
  exact lt_of_mul_lt_mul_left (t.trans_le b) (Nat.zero_le C)

end Erdos1189.Sieved
