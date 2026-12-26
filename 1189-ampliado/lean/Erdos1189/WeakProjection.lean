import Erdos1189.Dyadic

/-! Projection is justified at each separate budget. In a critical
target of size j no row can be missed, so weak subsumption by a
winner of size at most j is automatically bijective. -/
namespace Erdos1189.Fusion
open Finset Grid Transport
variable {a b c : Atom} {A B C : Demand} {U S : Mask} {d e r s t z j : ℕ} {F G : Family}

def labels (A : Demand) : Mask := A.image Prod.fst

theorem labels_le : (labels A).card ≤ A.card := card_image_le
theorem label_subset (g : Good U A) : labels A ⊆ U :=
  image_subset_iff.mpr (fun _ m => (g _ m).1)

theorem covered (v : ∀ i ∈ U, 1 < i) (g : Good U A) (p : Apart A)
    (w : Span (period U) A) : IsCoveringSet (labels A) := by
  apply (period_iff v (label_subset g)).mp
  have f (i) (m : i ∈ labels A) : ∃ t, (i,t) ∈ A := by
    obtain ⟨a,n,rfl⟩ := mem_image.mp m
    exact ⟨a.2,n⟩
  choose! r ok using f
  refine ⟨r,fun d m => (g _ (ok d m)).2,?_⟩
  intro z m
  obtain ⟨a,t,u⟩ := w _ (mem_range.mp m)
  have l : a.1 ∈ labels A := mem_image_of_mem _ t
  have e : a.2 = r a.1 := congrArg Prod.snd (p a t _ (ok _ l) rfl)
  exact ⟨a.1,l,Eq.trans u ((Nat.mod_eq_of_lt (g _ t).2).trans e)⟩

theorem marked (v : ∀ i ∈ U, 1 < i) (s : S ⊆ U) (w : IsCoveringSet S) :
    ∃ B, Target U S.card B ∧ Span (period U) B ∧ labels B = S := by
  obtain ⟨r,u,c⟩ := (period_iff v s).mpr w
  let f (d : ℕ) := (d,r d)
  let B := S.image f
  refine ⟨B,⟨?_,card_image_le,?_⟩,?_,?_⟩
  · intro a m
    obtain ⟨d,h,rfl⟩ := mem_image.mp m
    exact ⟨s h,u _ h⟩
  · intro a m b n h
    obtain ⟨d,p,rfl⟩ := mem_image.mp m
    obtain ⟨e,q,rfl⟩ := mem_image.mp n
    exact congrArg f h
  · intro z l
    obtain ⟨d,m,e⟩ := c z (mem_range.mpr l)
    exact ⟨f d,mem_image_of_mem _ m,e.trans (Nat.mod_eq_of_lt (u d m)).symm⟩
  · simp [labels,B,image_image,Function.comp_def,f]

theorem salvage (v : ∀ i ∈ U, 1 < i) (c : Target U j B)
    (h : Below A B) (w : Span (period U) A) (ir : IsIrreducibleCoveringSet (labels B))
    (cap : A.card ≤ (labels B).card) : Leads (labels A) (labels B) := by
  unfold Below at h
  choose! f maps sub using h
  let C := A.image f
  have l : C ⊆ B := image_subset_iff.mpr (fun a m => maps _ m)
  have hC : Below A C := fun a m => ⟨f a,mem_image_of_mem _ m,sub _ m⟩
  have win : IsCoveringSet (labels C) := covered v (fun a m => c.1 a (l m))
    (fun a m b n => c.2.2 a (l m) b (l n)) (hC.span w)
  have e : labels C = labels B := by
    have le : labels C ⊆ labels B := image_mono Prod.fst l
    exact Subset.antisymm le (Classical.byContradiction fun n => ir.2 _ ⟨le,n⟩ win)
  let π := fun a => (f a).1
  have ep : A.image π = labels B := by
    change (A.image f).image Prod.fst = labels B at e
    rw [image_image] at e
    exact e
  have inj : Set.InjOn π A :=
    card_image_iff.mp (card_image_le.antisymm (cap.trans (card_le_card ep.symm.le)))
  intro T mt
  let W := A.filter fun a => a.1 ∈ T
  have need : T ⊆ W.image Prod.fst := by
    intro i mi
    obtain ⟨a,m,rfl⟩ := mem_image.mp (mem_powerset.mp mt mi)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨m,mi⟩)
  have sw : W ⊆ A := filter_subset _ _
  refine (card_le_card need).trans (card_image_le.trans (card_le_card_of_injOn π ?_
    (inj.mono (show (↑W : Set Atom) ⊆ A from sw))))
  intro a ma
  obtain ⟨t,q⟩ := mem_filter.mp ma
  exact mem_lower.mpr ⟨mem_image_of_mem _ (maps _ t),a.1,q,(sub _ t).1⟩

end Erdos1189.Fusion
