import Erdos1189.DaTags
import Erdos1189.KcData

/-! The auxiliary index primes are smaller than the digital addresses.
It suffices to control the exclusion cost against their minimum. -/
namespace Erdos1189.Dense.Ka
open Finset Filter Dc Kc
open scoped Classical
noncomputable section

variable {l n b H k : ℕ} {f : ℕ → Scope} {L : Scope}

theorem lost (H : ℕ) (n l : ℕ) (f : ℕ → Scope)
    (le : ∀ p ∈ L, 4*b*L.card < p) :
    4*b*((Icc 1 H).filter (dlGood n l f)).card ≤ 4*b*(tags n l f L H).card + H := by
  let T (p : ℕ) := (range H.succ).filter fun a => a ≠ 0 ∧ p ∣ a
  have sub : ((Icc 1 H).filter (dlGood n l f)) ⊆ tags n l f L H ∪ L.biUnion T := by
    intro a ha
    obtain ⟨r,h⟩ := mem_filter.mp ha
    obtain ⟨u,v⟩ := mem_Icc.mp r
    by_cases w : ∀ p ∈ L, ¬p ∣ a
    · exact mem_union_left _ (mem_tags.mpr ⟨⟨u,v⟩,h,w⟩)
    push Not at w
    obtain ⟨p,hp,e⟩ := w
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr
      ⟨mem_range.mpr (by omega),by omega,e⟩⟩)
  have m := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le (s:=L) (t:=T)) _))
  refine (Nat.mul_le_mul_left (4*b) m).trans ?_
  rw [mul_add,mul_sum]
  apply Nat.add_le_add_left
  have small (p) (hp : p ∈ L) : 4*b*(T p).card ≤ H/L.card := by
    rw [show (T p).card = H/p from Nat.card_multiples' H p]
    rw [Nat.le_div_iff_mul_le (card_pos.mpr ⟨p,hp⟩),mul_right_comm]
    exact (Nat.mul_le_mul_right _ (le _ hp).le).trans (Nat.mul_div_le ..)
  refine (sum_le_sum small).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_div_le ..

theorem enough (g : supplyTags l f n (2*b)) (le : ∀ p ∈ L, 4*b*L.card < p)
    (bp : 2 ≤ b) (hh : n^50 ≤ H) (e : 2*b*k ≤ (2*b-1)*H) :
    k ≤ (tags n l f L H).card := by
  have r := g H hh
  have hb : (0:ℝ) < b := by positivity
  have z : (4*(b:ℝ)-1)*H ≤ 4*(b:ℝ)*(((Icc 1 H).filter (dlGood n l f)).card:ℝ) := by
    push_cast at r
    field_simp at r
    linarith [Nat.cast_nonneg (α:=ℝ) H]
  have j : (4*b-1)*H ≤ 4*b*((Icc 1 H).filter (dlGood n l f)).card := by
    rw [← Nat.cast_le (α:=ℝ), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 4*b)]
    push_cast
    exact z
  have t := lost H n l f le
  rw [Nat.sub_mul,one_mul,mul_assoc,mul_assoc] at j e
  rw [mul_assoc,mul_assoc 4 b (tags n l f L H).card] at t
  apply le_of_mul_le_mul_left _ (by omega : 0 < 2*b)
  rw [mul_assoc,mul_assoc]
  have : H ≤ b * H := Nat.le_mul_of_pos_left _ (by omega)
  omega

end
end Erdos1189.Dense.Ka
