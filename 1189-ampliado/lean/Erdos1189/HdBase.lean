import Erdos1189.HbRoom
import Erdos1189.HcTail

/-! Any fixed number of deletions can be chosen freely in at least
half the labels of a suitably enlarged set. Distinct deletions
give distinct stable sets at the requested rank. -/
namespace Erdos1189.Sieved
open Finset Filter Grid
open scoped Classical

variable {U : Mask} {k q d : ℕ}

namespace Hd

theorem free (r : Room U k) (v : Stable U) (gap : k+q+d ≤ U.card) :
    k^d ≤ 2^d * d.factorial * (level U (k+q)).card := by
  obtain ⟨A,a,small,keep⟩ := r U Subset.rfl v
  obtain ⟨S,sa,su,sz⟩ := exists_subsuperset_card_eq a (by omega) gap
  have count : (S \ A).card.choose d ≤ (level U (k+q)).card := by
    rw [← card_powersetCard]
    apply card_le_card_of_injOn (fun X => S \ X)
    · intro X h
      obtain ⟨sub,eq⟩ := mem_powersetCard.mp h
      have inside : S \ X ⊆ U := sdiff_subset.trans su
      refine mem_level.mpr ⟨inside,?_,keep _ ?_ inside⟩
      · rw [card_sdiff_of_subset (sub.trans sdiff_subset),sz,eq,Nat.add_sub_cancel]
      intro x hx
      exact mem_sdiff.mpr ⟨sa hx,fun m => (mem_sdiff.mp (sub m)).2 hx⟩
    intro X hx Y hy e
    have eq := congrArg (fun Z => S \ Z) e
    change S \ (S \ X) = S \ (S \ Y) at eq
    rwa [Finset.sdiff_sdiff_eq_self ((mem_powersetCard.mp hx).1.trans sdiff_subset),
      Finset.sdiff_sdiff_eq_self ((mem_powersetCard.mp hy).1.trans sdiff_subset)] at eq
  have enough : k ≤ 2 * ((S \ A).card + 1 - d) := by
    rw [card_sdiff_of_subset sa]
    omega
  calc
    _ ≤ (2 * ((S \ A).card + 1 - d))^d := Nat.pow_le_pow_left enough d
    _ = 2^d * ((S \ A).card + 1 - d)^d := mul_pow ..
    _ ≤ 2^d * (S \ A).card.descFactorial d :=
      Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = 2^d * d.factorial * (S \ A).card.choose d := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ count

theorem headroom (q : ℕ) : ∀ᶠ k : ℕ in atTop, k+q ≤ (Fixed.finalStock k).card := by
  obtain ⟨b,_,h⟩ := Shell.short_exists q
  filter_upwards [eventually_ge_atTop 5,eventually_gt_atTop b,eventually_ge_atTop (12+b*(b+1))]
    with k a c f
  exact Shell.pools_grow h c f (Dense.answer_least a).1

end Hd

theorem base_small (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L * k^4 < (level (Fixed.finalStock k) (k+q)).card := by
  let C := 2^5 * Nat.factorial 5
  filter_upwards [room_final,Hd.headroom (q+5),eventually_gt_atTop (C*L)] with k r h b
  rw [←Nat.add_assoc] at h
  have p := Hd.free r (stable_stock _) h
  have pos : 0 < k := by omega
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le C)
  rw [←mul_assoc]
  refine (Nat.mul_lt_mul_of_pos_right b (pow_pos pos 4)).trans_le ?_
  rw [←pow_succ']
  exact p

end Erdos1189.Sieved
