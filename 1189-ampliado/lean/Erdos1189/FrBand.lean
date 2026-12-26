import Erdos1189.FnPairs
import Erdos1189.FbRanks

/-! Independent choices in the middle third. Doubling a label moves
the allowed marks, modulo the smaller label, to the two outer thirds.
The half-open endpoints keep the classes disjoint at equality. -/
namespace Erdos1189.Fixed.Fr
open Finset Grid

def band (k d : ℕ) :=
  (range d).filter fun a => d ≤ 3*a ∧ 3*a < 2*d ∧
    (d ≤ 6*width k ∨ a % (tag k d).1 = 0)

variable {k d p a b : ℕ}

theorem separated_band (u : a ∈ band k d) (v : b ∈ band k (2*d)) : b % d ≠ a := by
  obtain ⟨_,l,h,_⟩ := mem_filter.mp u
  obtain ⟨_,ll,hh,_⟩ := mem_filter.mp v
  by_cases e : b < d
  · rw [Nat.mod_eq_of_lt e]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : d ≤ b),Nat.mod_eq_of_lt (by omega : b-d < d)]
  omega

private theorem scale_range {t : ℕ} (ht : 6 ≤ t) (hp : 0 < p) (e : d = t*p)
    (idp : (tag k d).1 = p) :
    t/6 ≤ (band k d).card := by
  conv_lhs => rw [← card_range (t/6)]
  apply card_le_card_of_injOn (fun i => ((t+2)/3+i)*p)
  · intro i hi
    have cap := mem_range.mp hi
    let m := (t+2)/3+i
    have hm : t ≤ 3*m := by unfold m; omega
    have hl : 3*m < 2*t := by unfold m; omega
    have hs : m < t := by omega
    change m*p ∈ band k d
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,Or.inr ?_⟩
    · rw [e]
      exact Nat.mul_lt_mul_of_pos_right hs hp
    · rw [e,←mul_assoc]
      exact Nat.mul_le_mul_right p hm
    · rw [e,←mul_assoc,←mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hl hp
    · rw [idp,Nat.mul_mod_left]
  intro i _ j _ eq
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hp eq)

theorem band_card (k : ℕ) {d : ℕ} (h : 1 < d) :
    d ≤ (band k d).card * (12*width k) := by
  by_cases small : d ≤ 6*width k
  · have mem : d/2 ∈ band k d :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega,.inl small⟩
    exact (show d ≤ 12*width k by omega).trans
      (Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨_,mem⟩))
  have hi : tag k d ∈ pieces k {d} := mem_image_of_mem _ (mem_singleton_self _)
  have hb : d ∈ block k {d} (tag k d) := mem_filter.mpr ⟨mem_singleton_self _, rfl⟩
  let p := (tag k d).1
  let t := d/p
  have hp : 0 < p := pieces_pos hi
  have hw : p ≤ width k := pieces_le hi
  have e : d = t*p := (Nat.div_mul_cancel (pieces_dvd hb)).symm
  have ht : 6 ≤ t :=
    (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_le_mul_left 6 hw).trans (by omega))
  have c := scale_range (k := k) ht hp e rfl
  calc
    d = t*p := e
    _ ≤ ((band k d).card*12)*width k := Nat.mul_le_mul (by omega) hw
    _ = _ := mul_assoc .. 

end Erdos1189.Fixed.Fr
