import Erdos1189.FjData

namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

variable {k N : ℕ} {D A S : Mask} {i : Piece}

theorem prefixes_subset (h : A ∈ prefixes S) : A ⊆ S := by
  rcases mem_insert.mp h with rfl | m
  · exact empty_subset _
  obtain ⟨_,_,rfl⟩ := mem_image.mp m
  exact filter_subset _ _

theorem mem_prefixes_self (S : Mask) : S ∈ prefixes S := by
  by_cases e : S = ∅
  · exact mem_insert.mpr (.inl e)
  have ne := Finset.nonempty_iff_ne_empty.mpr e
  exact mem_insert.mpr (.inr (mem_image.mpr
    ⟨S.max' ne, S.max'_mem ne, Finset.filter_eq_self.mpr fun _ h => le_max' S _ h⟩))

theorem singles_subset (h : A ∈ singles S) : A ⊆ S := by
  rcases mem_insert.mp h with rfl | m
  · exact Subset.rfl
  obtain ⟨_,_,rfl⟩ := mem_image.mp m
  exact erase_subset _ _

theorem singles_loss (h : A ∈ singles S) : S.card ≤ A.card + 1 := by
  rcases mem_insert.mp h with rfl | m
  · omega
  obtain ⟨_,hd,rfl⟩ := mem_image.mp m
  rw [card_erase_of_mem hd]
  omega

namespace Fj

theorem family_subset (h : A ∈ family k D i) : A ⊆ D := by
  have bi : block k D i ⊆ D := filter_subset _ _
  rcases mem_union.mp h with p | m
  · exact (prefixes_subset p).trans sdiff_subset
  rcases mem_union.mp m with a | b
  · exact (mem_powerset.mp a).trans bi
  obtain ⟨C,c,rfl⟩ := mem_image.mp b
  exact union_subset sdiff_subset ((mem_powerset.mp (mem_filter.mp c).1).trans bi)

theorem bases_subset (h : A ∈ bases k D) : A ⊆ D := by
  rcases mem_union.mp h with p | m
  · exact prefixes_subset p
  obtain ⟨_,_,a⟩ := mem_biUnion.mp m
  exact family_subset a

theorem union_bound {α : Type} {I : Finset α} {f : α → Finset Mask}
    (h : ∀ i ∈ I, (f i).card ≤ N) : (I.biUnion f).card ≤ I.card * N := by
  refine card_biUnion_le.trans ((sum_le_sum h).trans ?_)
  rw [sum_const,smul_eq_mul]

theorem prefixes_card (c : S.card ≤ N) : (prefixes S).card ≤ N+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans c) 1)

theorem singles_card (c : S.card ≤ N) : (singles S).card ≤ N+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans c) 1)

theorem deleted_card {F : Finset Mask} (sub : ∀ A ∈ F, A ⊆ D) (c : D.card ≤ N) :
    (F.biUnion singles).card ≤ F.card * (N+1) :=
  union_bound fun A a => singles_card ((card_le_card (sub A a)).trans c)

end Fj

theorem outline_subset (h : A ∈ outline k D) : A ⊆ D := by
  obtain ⟨_,a,b⟩ := mem_biUnion.mp h
  exact (singles_subset b).trans (Fj.bases_subset a)

end
end Erdos1189.Fixed
