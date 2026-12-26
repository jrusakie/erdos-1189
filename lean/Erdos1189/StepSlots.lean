import Erdos1189.ReserveSlots
/-! A one-pass construction of ordered representatives: no traversal of
a cover tree and no assignment to steps in advance. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}

variable {E Y C : Finset I} {a : I → J → ℕ}

def Stage (D : J → Finset ℕ) (S : I → Finset J) (U : Finset J) (A : Finset I)
    (T : Finset J) (E : Finset I) :=
  T ⊆ U ∧ inside S A U T ⊆ E ∧ E ⊆ A ∧ Slots D S E T

theorem stage_count (p : Stage D S U A T E) : capacity D T ≤ E.card :=
  (p.2.2.2 T Subset.rfl).trans (card_filter_le _ _)

theorem initial (D : J → Finset ℕ) (S : I → Finset J) (U : Finset J) (A : Finset I) :
    Stage D S U A ∅ (inside S A U ∅) := by
  refine ⟨empty_subset _,Subset.rfl,filter_subset _ _,fun W m => ?_⟩
  have t := subset_empty.mp m
  simp [t,capacity]

theorem stage_evade (w : Core D S U A) (h : Active S A U) (t : T ⊂ U)
    (v : ∀ i, (D i).Nonempty) (a : I → J → ℕ) :
    Evade D S T (inside S A U T) a := by
  obtain ⟨j,m⟩ := sdiff_nonempty.mpr t.2
  obtain ⟨b,n⟩ := mem_sdiff.mp m
  obtain ⟨i,f,r⟩ := h j b
  have k : inside S A U T ⊂ A := ⟨filter_subset _ _,fun q =>
    n ((member_inside.mp (q f)).2 j b r)⟩
  by_contra e
  unfold Evade at e
  push Not at e
  apply w.2 _ k
  let c (i : I) (j : J) := if a i j ∈ D j then a i j else (v j).choose
  refine ⟨c,fun i _ j _ _ => ?_,fun x l => ?_⟩
  · unfold c
    split
    · assumption
    · exact (v j).choose_spec
  · obtain ⟨i,h,g⟩ := e x (fun j p => l _ (t.1 p))
    refine ⟨i,h,fun j q m => ?_⟩
    have d := g _ ((member_inside.mp h).2 _ q m) m
    have y : a i j ∈ D j := d ▸ l _ q
    exact d.trans (ite_eq_left y).symm

theorem remaining_full (f : Full D S U A a) (g : T ⊆ U) (b : inside S A U T ⊆ Y)
    (w : Evade D S T Y a) :
    ∃ B ⊆ A, Disjoint Y B ∧ Full D S (U \ T) B a ∧
        ∀ i ∈ B, ∃ j ∈ U \ T, j ∈ S i := by
  obtain ⟨x,h,n⟩ := w
  let B := A.filter fun i => Reads S T x (a i) i
  have d : Disjoint Y B := disjoint_left.mpr fun i m l => n _ m (mem_filter.mp l).2
  refine ⟨B,filter_subset _ _,d,⟨fun i m j k =>
      f.1 i (mem_filter.mp m).1 j (mem_sdiff.mp k).1,?_⟩,?_⟩
  · intro y p
    let z (j : J) := if j ∈ T then x j else y j
    have l (j : J) (q : j ∈ U) : z j ∈ D j := by
      unfold z
      split
      · exact h _ (by assumption)
      · exact p j (mem_sdiff.mpr ⟨q,by assumption⟩)
    obtain ⟨i,m,e⟩ := f.2 z l
    refine ⟨i,mem_filter.mpr ⟨m,fun j t s => ?_⟩,fun j t s => ?_⟩
    · simpa only [z,ite_eq_left t] using e _ (g t) s
    · simpa only [z,ite_eq_right (mem_sdiff.mp t).2] using e _ (mem_sdiff.mp t).1 s
  · intro i m
    by_contra! e
    apply disjoint_left.mp d _ m
    refine b (member_inside.mpr ⟨(mem_filter.mp m).1,fun j r l => ?_⟩)
    exact by_contradiction fun q => e _ (mem_sdiff.mpr ⟨r,q⟩) l

theorem continuation (w : Core D S U A) (h : Active S A U) (f : Full D S U A a)
    (v : ∀ i, (D i).Nonempty) (p : Stage D S U A T E) (t : ¬U ⊆ T) :
    ∃ B ⊆ A, Full D S (U \ T) B a ∧ (∀ i ∈ B, ∃ j ∈ U \ T, j ∈ S i) ∧
      ∀ j ∈ U \ T, ∀ R ⊆ B, R.card = (D j).card - 1 → (∀ i ∈ R, j ∈ S i) →
        Stage D S U A (insert j T) ((E ∪ R) ∪ inside S A U (insert j T)) := by
  obtain ⟨Y,l,m,r,q⟩ := reserve_slots v p.2.2.2 p.2.1 (stage_evade w h ⟨p.1,t⟩ v a)
  obtain ⟨B,b,d,g,s⟩ := remaining_full f p.1 m q
  refine ⟨B,b,g,s,fun j k R z u e =>
    ⟨insert_subset (mem_sdiff.mp k).1 p.1,subset_union_right,
      union_subset (union_subset p.2.2.1 (z.trans b)) (filter_subset _ _),?_⟩⟩
  exact slots_increase (slots_adjoin r u e (d.mono_right z))
    (union_subset (l.trans (subset_union_left.trans subset_union_left))
      (subset_union_right.trans subset_union_left))

end
end Erdos1189.Incidence
