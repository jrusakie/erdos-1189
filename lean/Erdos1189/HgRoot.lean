import Erdos1189.HgSeal

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

/-! Fix the maximum and the whole small part before entering the
recursion. There are at most k root choices per height. -/

def entry (k x : ℕ) (U F : Mask) :=
  shrinkTo (insert x F) ((U \ front k U) ∪ F)

def starts (k x : ℕ) (U : Mask) :=
  ((front k U).powerset.image (entry k x U)).filter (admitted k)

theorem mem_starts : B ∈ starts k x U ↔
    admitted k B ∧ ∃ F ⊆ front k U, entry k x U F = B := by
  simp [starts,and_comm]

theorem start_count (x : ℕ) (U : Mask) (p : 0 < k) : (starts k x U).card ≤ k := by
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [card_powerset]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (low_card (A:=front k U) inter_subset_right)).trans (Nat.pow_log_le_self _ p.ne')

theorem start_sub (h : B ∈ starts k x U) : x ∈ B.1 ∧ B.2 ⊆ U := by
  obtain ⟨_,F,g,rfl⟩ := mem_starts.mp h
  exact ⟨mem_insert_self _ _, (shrink _).trans
    (union_subset sdiff_subset (g.trans inter_subset_left))⟩

theorem entry_front (a : F ⊆ front k U) (t : A ∈ interior (entry k x U F)) :
    front k A = F := by
  obtain ⟨r,s⟩ := inter_shrink t
  refine Subset.antisymm ?_ (subset_inter ((subset_insert _ _).trans r) (a.trans inter_subset_right))
  intro i h
  obtain ⟨y,z⟩ := mem_inter.mp h
  rcases mem_union.mp (s y) with l | l
  · obtain ⟨u,v⟩ := mem_sdiff.mp l
    exact (v (mem_inter.mpr ⟨u,z⟩)).elim
  exact l

theorem start_good (h : B ∈ starts k x U) : Good k B.1 B.2 := by
  obtain ⟨v,F,g,rfl⟩ := mem_starts.mp h
  refine ⟨v,closed _,?_⟩
  apply Subset.trans _ (show F ⊆ insert x F from subset_insert _ _)
  exact le_of_eq (entry_front g (show (entry k x U F).2 ∈ interior (entry k x U F)
    from mem_band.mpr ⟨v.1,Subset.rfl⟩))

theorem start_disjoint (k x : ℕ) (U : Mask) :
    Set.PairwiseDisjoint ↑(starts k x U) interior := by
  intro B b C c ne
  obtain ⟨_,F,h,rfl⟩ := mem_starts.mp b
  obtain ⟨_,S,g,rfl⟩ := mem_starts.mp c
  apply disjoint_left.mpr
  intro A u v
  exact ne (congrArg (entry k x U) ((entry_front h u).symm.trans (entry_front g v)))

theorem start_choose (w : IsIrreducibleCoveringSet A) (c : A.card = k)
    (t : x ∈ A) (s : A ⊆ U) : ∃ B ∈ starts k x U, A ∈ interior B := by
  have g : front k A ⊆ front k U := inter_subset_inter s Subset.rfl
  have u : insert x (front k A) ⊆ A := insert_subset t inter_subset_left
  have y : A ⊆ (U \ front k U) ∪ front k A := by
    intro i hi
    by_cases h : i ∈ front k U
    · exact mem_union_right _ (mem_inter.mpr ⟨hi,(mem_inter.mp h).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨s hi,h⟩)
  exact ⟨_,mem_starts.mpr ⟨valid_shrink w c u y,_,g,rfl⟩,mem_band.mpr ⟨u,preserve w y⟩⟩

end Erdos1189.Sieved
