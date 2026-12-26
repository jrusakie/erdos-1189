import Erdos1189.FkPrefix

/-! A label in a nonempty support determines its global block.
The overcount may choose any label as the first one and allows it
to occur again among the remaining labels. -/
namespace Erdos1189.Fixed.Fk
open Finset Grid
open scoped Classical
noncomputable section

def pointed (k j : ℕ) (U : Mask) :=
  U.biUnion fun d =>
    ((block k U (tag k d)).powersetCard (j-1)).image (insert d)

variable {k j : ℕ} {U A B D : Mask} {i : Piece}

theorem pointed_card (j : ℕ) (s : U ⊆ Icc 1 (4*k)) :
    (pointed k j U).card ≤ U.card * (64*threshold k).choose (j-1) := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _d ∈ U, (64*threshold k).choose (j-1) := by
      apply sum_le_sum
      intro d _
      refine card_image_le.trans ?_
      rw [card_powersetCard]
      exact Nat.choose_le_choose _ (block_card_le s)
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem in_pointed (r : 0 < j) (hj : A.card = j) (h : A ⊆ block k U i) :
    A ∈ pointed k j U := by
  obtain ⟨d,hd⟩ := card_pos.mp (hj.symm ▸ r : 0 < A.card)
  obtain ⟨hu,tagEq⟩ := mem_filter.mp (h hd)
  refine mem_biUnion.mpr ⟨d,hu,mem_image.mpr ⟨A.erase d,?_,insert_erase hd⟩⟩
  rw [tagEq,mem_powersetCard,card_erase_of_mem hd,hj]
  exact ⟨(erase_subset ..).trans h,rfl⟩

theorem exterior_large (i : Piece) (s : D ⊆ Icc 1 (4*k)) (h : k ≤ D.card) :
    k ≤ (D \ block k D i).card + 64*threshold k := by
  have cap : (block k D i).card ≤ 64*threshold k := block_card_le s
  rw [card_sdiff_of_subset (show block k D i ⊆ D from filter_subset _ _)]
  omega

end
end Erdos1189.Fixed.Fk
