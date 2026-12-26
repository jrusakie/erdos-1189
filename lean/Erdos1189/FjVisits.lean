import Erdos1189.FjBase

/-! Every actual visit contributes its own chain of prefixes. In a
local trial the opposite group remains entirely absent even when
the chosen side has been fully assigned. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

variable {k : ℕ} {D A S H : Mask} {i : Piece} {v : Visit}

namespace Fj

theorem zone_subset (p : S ⊆ block k D i) (a : threshold k ≤ (block k D i \ S).card) :
    (prefixes S ∪ ((prefixes S).image fun C => (D \ block k D i) ∪ C)) ⊆ family k D i := by
  intro B h
  apply mem_union_right
  rcases mem_union.mp h with l|r
  · exact mem_union_left _ (mem_powerset.mpr ((prefixes_subset l).trans p))
  obtain ⟨C,c,rfl⟩ := mem_image.mp r
  have t := prefixes_subset c
  exact mem_union_right _ (mem_image.mpr
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr (t.trans p),
      a.trans (card_le_card (sdiff_subset_sdiff Subset.rfl t))⟩,rfl⟩)

theorem centers_subset (h : v ∈ (Walk.centers k D H).visits) :
    Visit.supports k D v ⊆ bases k D := by
  simp only [Walk.centers,Walk.loop,Walk.trial,Multiset.mem_sum,Multiset.mem_singleton] at h
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  exact subset_union_left

theorem forks_subset (h : v ∈ (Walk.forks k D H).visits) :
    Visit.supports k D v ⊆ bases k D := by
  simp only [Walk.forks,Walk.loop,Walk.both,Walk.trial,Multiset.mem_add,Multiset.mem_sum,
    Multiset.mem_singleton] at h
  obtain ⟨i,hi,r,_,P,p,a,_,h⟩ := h
  have sub : family k D i ⊆ bases k D := fun _ h =>
    mem_union_right _ (mem_biUnion.mpr ⟨i,hi,h⟩)
  refine Subset.trans ?_ sub
  obtain ⟨l,u,w⟩ := mem_parts.mp p
  rcases h with (rfl | ⟨_,_,rfl⟩) | ⟨_,_,rfl⟩
  · exact subset_union_left
  · exact zone_subset l w
  · exact zone_subset (S:=block k D i \ P) sdiff_subset
      (by rw [Finset.sdiff_sdiff_eq_self l]; exact u)

theorem traced_subset (h : v ∈ (tracedScan k D).visits) :
    Visit.supports k D v ⊆ bases k D := by
  unfold tracedScan at h
  rcases Multiset.mem_add.mp h with c|f
  · exact centers_subset c
  exact forks_subset f

end Fj

theorem mem_footprint :
    A ∈ footprint k D ↔ ∃ S, A ∈ singles S ∧
      (S = D ∨ ∃ v ∈ (tracedScan k D).visits, S ∈ Visit.supports k D v) := by
  simp only [footprint,mem_biUnion,mem_insert,Multiset.mem_toFinset]
  exact exists_congr fun _ => and_comm

theorem footprint_subset (k : ℕ) (D : Mask) : footprint k D ⊆ outline k D := by
  intro A h
  obtain ⟨S,hs,h⟩ := mem_footprint.mp h
  refine mem_biUnion.mpr ⟨S,?_,hs⟩
  rcases h with rfl | ⟨v,hv,m⟩
  · exact mem_union_left _ (mem_prefixes_self _)
  exact Fj.traced_subset hv m

end
end Erdos1189.Fixed
