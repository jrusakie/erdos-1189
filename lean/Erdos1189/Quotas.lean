import Erdos1189.Ideals

/-! Divisibility cones as pairs of one-sided quota constraints.
The positive certificates need not be contained in the candidate pool. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D U S T J : Mask} {d k x : ℕ} {P N : Collection}

theorem Leads.lower_le (g : Leads A B) (T : Mask) : (lower T A).card ≤ (lower T B).card := by
  refine (g _ (mem_powerset.mpr (filter_subset _ _))).trans (card_le_card ?_)
  intro b hb
  obtain ⟨bb,a,ha,dv⟩ := mem_lower.mp hb
  obtain ⟨_,u,m,z⟩ := mem_lower.mp ha
  exact mem_lower.mpr ⟨bb,u,m,dv.trans z⟩

abbrev Need := Mask × ℕ
abbrev Needs := Finset Need
abbrev ChoiceOfCuts := Mask → Mask

def live (q : Need) (S : Mask) : Prop := q.2 ≤ (S ∩ q.1).card
def meets (Q : Needs) (S : Mask) : Prop := ∀ q ∈ Q, live q S

instance (q : Need) (S : Mask) : Decidable (live q S) := by unfold live; infer_instance
instance (Q : Needs) (S : Mask) : Decidable (meets Q S) := by unfold meets; infer_instance

def blue (U C T : Mask) : Need :=
  (lower T U, (lower T U).card + 1 - (lower T C).card)
def red (U D T : Mask) : Need := (lower T U, (lower T D).card + 1)

theorem blue_iff (s : A ⊆ U) :
    live (blue U C T) (U \ A) ↔ (lower T A).card < (lower T C).card := by
  change (lower T U).card + 1 - (lower T C).card ≤ ((U \ A) ∩ lower T U).card ↔ _
  have sub : lower T U ⊆ U := filter_subset _ _
  have e : (U \ A) ∩ lower T U = lower T U \ A := by
    ext d
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩
  rw [e,lower_inter T s,inter_comm A]
  have z := card_sdiff_add_card_inter (lower T U) A
  omega

theorem red_iff (s : A ⊆ U) :
    live (red U D T) A ↔ (lower T D).card < (lower T A).card := by
  rw [lower_inter T s]
  exact Iff.rfl

def pick (Q : Collection) (f : ChoiceOfCuts) (F : Mask → Mask → Need) : Needs :=
  Q.image fun A => F A (f A)

theorem pick_iff {Q : Collection} {V : Mask → Mask} {F : Mask → Mask → Need} :
    (∀ C ∈ Q, ∃ T ⊆ V C, live (F C T) S) ↔
      ∃ f : ChoiceOfCuts, (∀ C ∈ Q, f C ⊆ V C) ∧ meets (pick Q f F) S := by
  constructor
  · intro h
    choose! f hf e using h
    refine ⟨f,hf,?_⟩
    intro q m
    obtain ⟨C,c,rfl⟩ := mem_image.mp m
    exact e C c
  · rintro ⟨f,h,e⟩ C c
    exact ⟨_,h C c,e _ (mem_image_of_mem _ c)⟩

theorem miss_blue (s : A ⊆ U) :
    ¬ blockedBy P A ↔ ∃ f : ChoiceOfCuts, (∀ C ∈ P, f C ⊆ C) ∧
      meets (pick P f (blue U)) (U \ A) := by
  rw [← pick_iff (V:=fun C => C)]
  constructor
  · intro h C m
    obtain ⟨T,t,l⟩ := deficit_iff.mp (show ¬Leads C A from fun v => h ⟨C,m,v⟩)
    exact ⟨T,t.trans sdiff_subset,(blue_iff s).mpr l⟩
  · rintro h ⟨C,m,v⟩
    obtain ⟨T,_,l⟩ := h C m
    exact ((blue_iff s).mp l).not_ge (v.lower_le T)

theorem miss_red (s : A ⊆ U) :
    ¬ excludedBy N A ↔ ∃ g : ChoiceOfCuts, (∀ D ∈ N, g D ⊆ U \ D) ∧
      meets (pick N g (red U)) A := by
  rw [←pick_iff (V:=fun D => U \ D)]
  constructor
  · intro h D m
    obtain ⟨T,t,l⟩ := deficit_iff.mp (show ¬Leads A D from fun v => h ⟨D,m,v⟩)
    exact ⟨T,t.trans (sdiff_subset_sdiff s Subset.rfl),(red_iff s).mpr l⟩
  · rintro h ⟨D,m,v⟩
    obtain ⟨T,_,l⟩ := h D m
    exact ((red_iff s).mp l).not_ge (v.lower_le T)

end Erdos1189.Transport
