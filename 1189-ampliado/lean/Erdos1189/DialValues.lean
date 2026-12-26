import Erdos1189.DialSubset
namespace Erdos1189.Barrier.Dial
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
open Erdos1189.Box Erdos1189.Low
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {ξ : K} {P : Collection}

/-! The slopes of the high rows are a permutation of all nonzero
residues. No primitive root conjecture is needed. -/

def value (p : ℕ) (i : ↥(hand p)) := -((period (hand p) / i.val : ℕ) : ZMod p)
def key (p : ℕ) := -((clock (p-1) : ℕ) : ZMod p)

variable [Fact p.Prime] (b : 7 ≤ p)

include b in
theorem live : key p ≠ 0 := by
  rw [key,neg_ne_zero,Ne,ZMod.natCast_eq_zero_iff]
  exact outside (Fact.out) b

include b in
theorem fixed {i : ↥(hand p)} (h : i.val ∈ base (p-1)) : value p i = 0 := by
  rw [value,full Fact.out b,mul_comm,Nat.mul_div_assoc _ (reads h),
    Nat.cast_mul,ZMod.natCast_self,zero_mul,neg_zero]

include b in
theorem weighted {i : ↥(hand p)} (e : i.val = j*p) :
    value p i * (j : ZMod p) = key p := by
  have g : period (hand p) / i.val * j = clock (p-1) := by
    apply Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos
    rw [mul_assoc,←e,Nat.div_mul_cancel (divides_period i.property),full Fact.out b]
  rw [value,key,neg_mul,←Nat.cast_mul,g]

include b in
theorem high_of {i : ↥(hand p)} (h : value p i ≠ 0) :
    ∃ j, j < p ∧ i.val = j*p := by
  rcases mem_union.mp i.property with a|a
  · exact False.elim (h (fixed b a))
  obtain ⟨j,hj,e⟩ := mem_image.mp a
  exact ⟨j,by have := (mem_Icc.mp hj).2; omega,e.symm⟩

include b in
theorem different : distinct (value p) := by
  intro i l h e
  obtain ⟨j,a,c⟩ := high_of b h
  obtain ⟨m,d,f⟩ := high_of b (e ▸ h)
  have w := weighted b c
  have y := weighted b f
  rw [←e] at y
  have g := congrArg ZMod.val (mul_left_cancel₀ h (w.trans y.symm))
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt d] at g
  exact Subtype.ext (by rw [c,f,g])

include b in
theorem surjects (c : ZMod p) (e : c ≠ 0) : ∃ i, value p i = c := by
  let z := key p / c
  have g : z ≠ 0 := div_ne_zero (live b) e
  have h : z.val ∈ Icc 1 (p-1) := mem_Icc.mpr
    ⟨Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero z).mpr g),Nat.le_sub_one_of_lt z.val_lt⟩
  let i : ↥(hand p) := ⟨_,high h⟩
  have w := weighted b (i:=i) (j:=z.val) rfl
  rw [ZMod.natCast_zmod_val] at w
  exact ⟨i,mul_right_cancel₀ g (w.trans (mul_div_cancel₀ _ e).symm)⟩

end
end Erdos1189.Barrier.Dial
