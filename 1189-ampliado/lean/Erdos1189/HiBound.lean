import Erdos1189.HiSearch
import Erdos1189.HhClimb
import Erdos1189.FoPairs
import Erdos1189.HeCost

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

open Filter

theorem square_fee (l : 5 ≤ k) (s : U.card ≤ 4*k) : (U.card + 3)^2 ≤ 25*k^4 := by
  calc
    _ ≤ (5*k)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 25*k^2 := by ring
    _ ≤ 25*k^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

theorem overhead_fee (l : 5 ≤ k) (s : U.card ≤ 4*k) (t : m ≤ 4*k) :
    m * overhead k U ≤ 28*k^4 := by
  have a : k*1 ≤ k*k := Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ 4*k * (2*(k*k) + k*(5*k)) :=
      Nat.mul_le_mul t (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega)))
    _ = 28*k^3 := by ring
    _ ≤ 28*k^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

theorem search_fee (p : Short q b) (e : b ≤ Fixed.cutoff k) (l : 5 ≤ k)
    (s : finalStock k ⊆ Icc 1 (4*k)) :
    (search k).2 ≤ 28*k^4 +
      (2 * (∑ V ∈ charged k q b (finalStock k), Fc.charge k V) +
        25*k^4 * (layers (finalStock k) (Fixed.edge k)).card) := by
  have c : (finalStock k).card ≤ 4*k := by
    have := card_le_card s
    rw [Nat.card_Icc] at this
    omega
  rw [search,ite_eq_left l]
  refine (volume_cost p e Gc.test_ok l (Dense.answer_least l).1
    (U:=finalStock k) rfl _).trans ?_
  exact Nat.add_le_add (overhead_fee l c (Fo.height_upper l s))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (square_fee l c)) _)

theorem search_bound (q : ℕ) :
    ∃ C : ℕ, ∀ᶠ k : ℕ in atTop, (search k).2 ≤ 28*k^4 +
      (2 * (C * (level (finalStock k) (k+q+1)).card) +
        25*k^4 * (layers (finalStock k) (Fixed.edge k)).card) := by
  obtain ⟨b,_,p⟩ := short_exists (q+1)
  obtain ⟨C,c⟩ := charged_pay (q+1) b
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop 5,eventually_ge_atTop (2^b),c,final_range]
    with k l h a r
  have e : b ≤ Fixed.cutoff k :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : k ≠ 0)).mpr h
  rw [← Nat.add_assoc] at a
  exact (search_fee p e l r).trans (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ a) _) _)

end Erdos1189.Sieved
