import Erdos1189.Edges

/-! A cut description of divisor matching. A failed test needs a
down-set generated only by slots missing on the other side. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D U S T J : Mask} {d k x : ℕ} {P N : Collection}

def IdealIn (J U : Mask) : Prop :=
  J ⊆ U ∧ ∀ a ∈ J, ∀ b ∈ U, b ∣ a → b ∈ J

theorem lower_ideal (T U : Mask) : IdealIn (lower T U) U := by
  refine ⟨filter_subset _ _,fun a ma b hb ba => ?_⟩
  obtain ⟨_,t,h,dv⟩ := mem_lower.mp ma
  exact mem_lower.mpr ⟨hb,t,h,ba.trans dv⟩

theorem self_lower (s : T ⊆ U) : T ⊆ lower T U :=
  fun a h => mem_lower.mpr ⟨s h,a,h,dvd_refl _⟩

theorem lower_inter (T : Mask) (s : B ⊆ U) : lower T B = B ∩ lower T U := by
  ext a
  simp only [mem_lower,mem_inter]
  exact ⟨fun h => ⟨h.1,s h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem Leads.ideal (h : Leads A B) (s : B ⊆ U) (t : IdealIn J U) :
    (A ∩ J).card ≤ (B ∩ J).card := by
  refine (h _ (mem_powerset.mpr inter_subset_left)).trans (card_le_card ?_)
  intro b hb
  obtain ⟨bb,a,ma,dv⟩ := mem_lower.mp hb
  exact mem_inter.mpr ⟨bb,t.2 a (mem_inter.mp ma).2 b (s bb) dv⟩

theorem deficit_iff :
    ¬ Leads A B ↔ ∃ T ⊆ A \ B, (lower T B).card < (lower T A).card := by
  constructor
  · intro h
    unfold Leads at h
    push Not at h
    obtain ⟨S,hs,lt⟩ := h
    have s := mem_powerset.mp hs
    let T := S \ B
    refine ⟨T,sdiff_subset_sdiff s Subset.rfl,?_⟩
    have sub : lower T B ∪ (S \ lower T A) ⊆ lower S B := by
      intro b hb
      rcases mem_union.mp hb with v|v
      · obtain ⟨m,a,u,dv⟩ := mem_lower.mp v
        exact mem_lower.mpr ⟨m,a,(mem_sdiff.mp u).1,dv⟩
      obtain ⟨bS,n⟩ := mem_sdiff.mp v
      have bb : b ∈ B := by
        by_contra ng
        exact n (mem_lower.mpr ⟨s bS,b,mem_sdiff.mpr ⟨bS,ng⟩,dvd_refl _⟩)
      exact mem_lower.mpr ⟨bb,b,bS,dvd_refl _⟩
    have dis : Disjoint (lower T B) (S \ lower T A) := by
      apply disjoint_left.mpr
      intro b v z
      obtain ⟨m,n⟩ := mem_sdiff.mp z
      exact n (mem_lower.mpr ⟨s m,(mem_lower.mp v).2⟩)
    have l := (card_le_card sub).trans_lt lt
    rw [card_union_of_disjoint dis] at l
    have f := card_sdiff_add_card_inter S (lower T A)
    have r : (S ∩ lower T A).card ≤ (lower T A).card := card_le_card inter_subset_right
    change (lower T B).card < (lower T A).card
    omega
  · rintro ⟨T,_,l⟩ g
    have t := g _ (mem_powerset.mpr (show lower T A ⊆ A from filter_subset _ _))
    apply l.not_ge
    refine t.trans (card_le_card ?_)
    intro b hb
    obtain ⟨bb,a,ha,dv⟩ := mem_lower.mp hb
    obtain ⟨_,u,m,z⟩ := mem_lower.mp ha
    exact mem_lower.mpr ⟨bb,u,m,dv.trans z⟩

theorem ideal_iff (a : A ⊆ U) (b : B ⊆ U) :
    Leads A B ↔ ∀ J, IdealIn J U → (A ∩ J).card ≤ (B ∩ J).card := by
  refine ⟨fun h _ => h.ideal b,fun h => ?_⟩
  by_contra n
  obtain ⟨T,_,t⟩ := deficit_iff.mp n
  rw [lower_inter T a,lower_inter T b] at t
  exact t.not_ge (h _ (lower_ideal T U))

theorem complement (a : A ⊆ U) (b : B ⊆ U) :
    Leads A B ↔ Leads (U \ B) (U \ A) := by
  rw [ideal_iff a b, ideal_iff sdiff_subset sdiff_subset (U := U)]
  refine forall_congr' fun J => forall_congr' fun t => ?_
  have eq (S : Mask) : (U \ S) ∩ J = J \ S := by
    ext d
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨t.1 h.1,h.2⟩,h.1⟩⟩
  rw [eq,eq,inter_comm A,inter_comm B]
  have z := card_sdiff_add_card_inter J A
  have w := card_sdiff_add_card_inter J B
  omega

end Erdos1189.Transport
