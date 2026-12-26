import Erdos1189.FpWalk

/-! The exact tie-break is the minimum key among all answers of
least height. It is preserved by reducing sibling answers in pairs. -/
namespace Erdos1189.Fixed.Gb
open Finset Grid Transport Direct Split Tiling Shell

variable {A B : Mask} {F H : Collection}

theorem key_read (h : F.Nonempty) :
    key (readOne F h) = (F.image key).min' (image_nonempty.mpr h) := by
  obtain ⟨A,_,e⟩ := mem_image.mp (min'_mem (F.image key) (image_nonempty.mpr h))
  unfold readOne
  rw [← e]
  simp [key]

theorem mem_best :
    A ∈ best F ↔ A ∈ firsts F ∧ ∀ B ∈ firsts F, key A ≤ key B := by
  constructor
  · intro a
    unfold best at a
    split at a
    next h =>
      obtain rfl := mem_singleton.mp a
      refine ⟨(readOne_info h).1,fun B m => ?_⟩
      rw [key_read]
      exact min'_le _ _ (mem_image_of_mem _ m)
    · contradiction
  rintro ⟨a,u⟩
  have h : (firsts F).Nonempty := ⟨_,a⟩
  have e : key A = ((firsts F).image key).min' (image_nonempty.mpr h) := by
    refine le_antisymm ?_ (min'_le _ _ (mem_image_of_mem _ a))
    rw [←key_read h]
    exact u _ (readOne_info h).1
  rw [best,dite_eq_left h,mem_singleton,readOne,← e]
  simp [key]

theorem best_restrict (a : A ∈ best F) (s : H ⊆ F) (m : A ∈ H) : A ∈ best H := by
  obtain ⟨u,t⟩ := mem_best.mp a
  obtain ⟨_,y⟩ := mem_filter.mp u
  refine mem_best.mpr ⟨mem_filter.mpr ⟨m,fun B b => y _ (s b)⟩,fun B b => ?_⟩
  obtain ⟨l,v⟩ := mem_filter.mp b
  exact t _ (mem_filter.mpr ⟨s l,fun C c => (v _ m).trans (y _ c)⟩)

theorem best_between (s : H ⊆ F) (t : best F ⊆ H) : best H = best F := by
  have u : best F ⊆ best H := fun _ a => best_restrict a s (t a)
  refine Subset.antisymm (fun A a => ?_) u
  obtain ⟨B,b,_⟩ := best_exists (s (best_OK a).1)
  exact (card_le_one.mp (best_small H) B (u b) A a) ▸ b

theorem best_union (F H : Collection) : best (best F ∪ best H) = best (F ∪ H) := by
  apply best_between
  · exact union_subset_union (fun _ a => (best_OK a).1) (fun _ a => (best_OK a).1)
  intro A a
  rcases mem_union.mp (best_OK a).1 with m|m
  · exact mem_union_left _ (best_restrict a subset_union_left m)
  · exact mem_union_right _ (best_restrict a subset_union_right m)

theorem best_empty : best ∅ = ∅ :=
  eq_empty_of_forall_notMem fun _ m => notMem_empty _ (best_OK m).1

end Erdos1189.Fixed.Gb
