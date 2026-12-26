import Erdos1189.Greedy

/-! Hall-tight sets are closed under union.
The indispensable labels of a matching problem have one joint witness. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D G R S T : Mask} {d r t : ℕ}

def Tight (G D T : Mask) : Prop := T ⊆ G ∧ (lower T D).card = T.card

theorem lower_mono (s : S ⊆ T) (v : A ⊆ B) : lower S A ⊆ lower T B := by
  intro d m
  obtain ⟨a,u,w,h⟩ := mem_lower.mp m
  exact mem_lower.mpr ⟨v a,u,s w,h⟩

theorem lower_union (S T D : Mask) :
    lower (S ∪ T) D = lower S D ∪ lower T D := by
  refine Subset.antisymm ?_ (union_subset (lower_mono subset_union_left Subset.rfl)
    (lower_mono subset_union_right Subset.rfl))
  intro d m
  obtain ⟨a,u,w,h⟩ := mem_lower.mp m
  rcases mem_union.mp w with l|l
  · exact mem_union_left _ (mem_lower.mpr ⟨a,u,l,h⟩)
  · exact mem_union_right _ (mem_lower.mpr ⟨a,u,l,h⟩)

theorem Tight.join (a : Tight G D S) (b : Tight G D T) (l : Leads G D) :
    Tight G D (S ∪ T) := by
  have u := union_subset a.1 b.1
  have i : S ∩ T ⊆ G := inter_subset_left.trans a.1
  have s : lower (S ∩ T) D ⊆ lower S D ∩ lower T D :=
    subset_inter (lower_mono inter_subset_left Subset.rfl)
      (lower_mono inter_subset_right Subset.rfl)
  have f := (l _ (mem_powerset.mpr i)).trans (card_le_card s)
  have e := card_union_add_card_inter (lower S D) (lower T D)
  rw [←lower_union,a.2,b.2,←card_union_add_card_inter S T] at e
  have g := l _ (mem_powerset.mpr u)
  exact ⟨u,by omega⟩

theorem tight_one (l : Leads G D) (fail : ¬Leads G (D.erase r)) :
    ∃ T, Tight G D T ∧ r ∈ lower T D := by
  unfold Leads at fail
  push Not at fail
  obtain ⟨T,m,f⟩ := fail
  have e : lower T (D.erase r) = (lower T D).erase r := by
    ext d
    simp only [mem_lower,mem_erase,and_assoc]
  rw [e] at f
  have ge := l _ m
  have a : r ∈ lower T D := by
    by_contra v
    rw [erase_eq_of_notMem v] at f
    omega
  have v := card_erase_add_one a
  exact ⟨T,⟨mem_powerset.mp m,by omega⟩,a⟩

theorem tight_all (l : Leads G D) (fail : ∀ r ∈ R, ¬Leads G (D.erase r)) :
    ∃ T, Tight G D T ∧ R ⊆ lower T D := by
  induction R using Finset.induction_on with
  | empty => exact ⟨∅,⟨empty_subset _,by simp [lower]⟩,empty_subset _⟩
  | @insert r R hr ih =>
    obtain ⟨S,h,m⟩ := tight_one l (fail _ (mem_insert_self r R))
    obtain ⟨T,p,s⟩ := ih (fun q e => fail q (mem_insert_of_mem e))
    refine ⟨S ∪ T,h.join p l,?_⟩
    rw [lower_union]
    exact insert_subset (mem_union_left _ m) (s.trans subset_union_right)

end Erdos1189.Transport
