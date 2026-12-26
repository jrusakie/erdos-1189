import Erdos1189.Contest

namespace Erdos1189.Grid.Scalar
open Finset
variable {W U V A B : Mask} {k K a b : ℕ} {j : Cut} {s : State}

theorem count_join (h : s ∈ table W (outside U j) full zero K 0)
    (l : A ⊆ inside U j) (r : B ⊆ inside U j) (d : Disjoint A B) :
    (s.1 ∪ (A ∪ B)).card = s.1.card + A.card + B.card := by
  have t := (mem_table.mp h).2.1
  have u := union_subset l r
  have e : Disjoint s.1 (A ∪ B) := by
    exact disjoint_left.mpr fun i m n => (mem_filter.mp (t m)).2 (mem_filter.mp (u n)).2
  rw [card_union_of_disjoint e,card_union_of_disjoint d,Nat.add_assoc]

def paired (W U : Mask) (k K : ℕ) (j : Cut) : Prop :=
  ∃ t ∈ dp W (outside U j) zero K 0, ∃ a ∈ range (K-t.1+1), ∃ b ∈ range (K-t.1+1),
    t.1+a+b ≤ k ∧ duet (rest W t.2.1 j true) (rest W t.2.1 j false) (inside U j) a b = true
instance (W U k K j) : Decidable (paired W U k K j) := by unfold paired; infer_instance

theorem paired_iff : paired W U k K j ↔ ∃ S ∈ divided W U K j, S.card ≤ k := by
  simp only [paired,dp_eq,duet_iff]
  constructor
  · rintro ⟨_,m,a,ha,b,hb,z,A,s,B,t,f,g,p,q,d⟩
    obtain ⟨r,h,rfl⟩ := mem_image.mp m
    have sa := f.trans (Nat.le_of_lt_succ (mem_range.mp ha))
    have tb := g.trans (Nat.le_of_lt_succ (mem_range.mp hb))
    refine ⟨r.1 ∪ (A ∪ B),mem_biUnion.mpr ⟨r,h,mem_image.mpr
      ⟨_,mem_join.mpr ⟨_,mem_local.mpr ⟨s,sa,p⟩,_,mem_local.mpr ⟨t,tb,q⟩,d,rfl⟩,rfl⟩⟩,?_⟩
    rw [count_join h s t d]
    exact (Nat.add_le_add (Nat.add_le_add_left f _) g).trans z
  · rintro ⟨S,m,z⟩
    obtain ⟨r,h,e⟩ := mem_biUnion.mp m
    obtain ⟨E,v,rfl⟩ := mem_image.mp e
    obtain ⟨A,i,B,u,d,rfl⟩ := mem_join.mp v
    obtain ⟨s,sa,p⟩ := mem_local.mp i
    obtain ⟨t,tb,q⟩ := mem_local.mp u
    rw [count_join h s t d] at z
    exact ⟨_,mem_image_of_mem forget h,A.card,mem_range.mpr (Nat.lt_succ_of_le sa),
      B.card,mem_range.mpr (Nat.lt_succ_of_le tb),z,A,s,B,t,le_rfl,le_rfl,p,q,d⟩

def feasible (W U : Mask) (k T : ℕ) (J : Finset Cut) : Prop :=
  (∃ D ∈ J.powerset, filled W U (charge J D) k (J.card*(T-1))) ∨
    (∃ j ∈ J, paired W U k (k-T) j)
instance (W U k T J) : Decidable (feasible W U k T J) := by unfold feasible; infer_instance

theorem feasible_iff {T : ℕ} {J : Finset Cut} :
    feasible W U k T J ↔ ∃ A ⊆ U, A.card ≤ k ∧ Possible W A := by
  have e : feasible W U k T J ↔ (portfolio W U k T J).Nonempty := by
    simp only [feasible,filled_iff,paired_iff,portfolio,concentrated,dispersed,
      Finset.Nonempty,mem_union,mem_biUnion,mem_filter]
    constructor
    · rintro (⟨D,m,S,f⟩ | ⟨j,m,S,h,q⟩)
      · exact ⟨S,Or.inl ⟨D,m,f⟩⟩
      · exact ⟨S,Or.inr ⟨⟨j,m,h⟩,q⟩⟩
    · rintro ⟨S,(⟨D,m,f⟩|⟨⟨j,m,h⟩,q⟩)⟩
      · exact Or.inl ⟨D,m,S,f⟩
      · exact Or.inr ⟨j,m,S,h,q⟩
  simp only [e,Finset.Nonempty,dichotomy]

end Erdos1189.Grid.Scalar
