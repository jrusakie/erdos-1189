import Erdos1189.HcTail

/-! Adding one fixed stable set W moves the lower rank up by q.
Recording the missing part of W makes this map injective. -/
namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical
noncomputable section

def charged (k q b : ℕ) (U : Mask) :=
  (layers U k).filter (fun D => q ≤ (Icc 2 b \ D).card)

namespace He
variable {k q b : ℕ} {U W D : Mask}

def encode (W D : Mask) : Mask × Mask := (D ∪ W, W \ D)

theorem restore (W D : Mask) : (encode W D).1 \ (encode W D).2 = D := by
  ext d
  simp only [encode,mem_sdiff,mem_union]
  tauto

theorem encode_inj (W : Mask) : Function.Injective (encode W) := by
  intro D E e
  have t := congrArg (fun z : Mask × Mask => z.1 \ z.2) e
  exact (restore W D).symm.trans (t.trans (restore W E))

theorem gain (low : Icc 2 b ⊆ W) (m : D ∈ charged k q b U) :
    D.card + q ≤ (D ∪ W).card := by
  have cap := (mem_filter.mp m).2
  have extra : Icc 2 b \ D ⊆ (D ∪ W) \ D :=
    sdiff_subset_sdiff (low.trans subset_union_right) Subset.rfl
  have a := cap.trans (card_le_card extra)
  have e := card_sdiff_add_card_eq_card (show D ⊆ D ∪ W from subset_union_left)
  omega

theorem encoded (stable : Stable W) (low : Icc 2 b ⊆ W) (sub : W ⊆ U) :
    (charged k q b U).image (encode W) ⊆ (layers U (k+q)) ×ˢ W.powerset := by
  intro z hz
  obtain ⟨D,m,rfl⟩ := mem_image.mp hz
  obtain ⟨du,cd,sd⟩ := mem_layers.mp (mem_filter.mp m).1
  refine mem_product.mpr ⟨mem_layers.mpr ⟨union_subset du sub,?_,sd.union stable⟩,
    mem_powerset.mpr sdiff_subset⟩
  exact (Nat.add_le_add_right cd _).trans (gain low m)

theorem lifted (k q : ℕ) (stable : Stable W) (low : Icc 2 b ⊆ W) (sub : W ⊆ U) :
    (∑ D ∈ charged k q b U, Fixed.Fc.charge k D) ≤
      2^W.card * (∑ G ∈ layers U (k+q), Fixed.Fc.charge (k+q) G) := by
  calc
    _ ≤ ∑ z ∈ (charged k q b U).image (encode W), Fixed.Fc.charge (k+q) z.1 := by
      rw [sum_image (encode_inj W).injOn]
      refine sum_le_sum fun D hd => ?_
      have e := gain low hd
      simp only [Fixed.Fc.charge,encode]
      omega
    _ ≤ ∑ z ∈ (layers U (k+q)) ×ˢ W.powerset, Fixed.Fc.charge (k+q) z.1 :=
      sum_le_sum_of_subset (encoded stable low sub)
    _ = _ := by
      rw [sum_product]
      simp only [sum_const,card_powerset,smul_eq_mul,←mul_sum]

end He
end
end Erdos1189.Sieved
