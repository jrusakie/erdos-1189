import Erdos1189.Pivots

/-! Subsupport replacement is sound at a local table even when
the other side chooses different owners after a deletion. -/
namespace Erdos1189.Grid
open Finset

def Retains (R F : Collection) : Prop := R ⊆ F ∧ ∀ S ∈ F, ∃ A ⊆ S, A ∈ R

theorem Retains.min_eq {R F : Collection} (h : Retains R F) : minimal R = minimal F := by
  ext S
  rw [mem_minimal,mem_minimal]
  constructor
  · rintro ⟨r,m⟩
    refine ⟨h.1 r,fun T ht ts => ?_⟩
    obtain ⟨A,at',ar⟩ := h.2 T ht
    exact m A ar ⟨at'.trans ts.1,fun v => ts.2 (v.trans at')⟩
  · rintro ⟨f,m⟩
    obtain ⟨A,sub,ar⟩ := h.2 S f
    have eq : A = S := Subset.antisymm sub (Classical.byContradiction fun hn => m A (h.1 ar) ⟨sub,hn⟩)
    exact ⟨eq ▸ ar,fun T tr => m T (h.1 tr)⟩

theorem Retains.map_union {R F : Collection} (h : Retains R F) (B : Mask) :
    Retains (R.image (fun S => B ∪ S)) (F.image (fun S => B ∪ S)) := by
  refine ⟨image_mono _ h.1,?_⟩
  rintro T ht
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
  obtain ⟨A,as',ar⟩ := h.2 S hs
  exact ⟨B ∪ A,union_subset_union Subset.rfl as',mem_image.mpr ⟨A,ar,rfl⟩⟩

theorem Retains.join {R F L G : Collection} (h : Retains R F) (g : Retains L G) :
    Retains (Grid.join R L) (Grid.join F G) := by
  constructor
  · intro S hs
    obtain ⟨A,ar,B,bl,dis,rfl⟩ := mem_join.mp hs
    exact mem_join.mpr ⟨A,h.1 ar,B,g.1 bl,dis,rfl⟩
  · intro S hs
    obtain ⟨A,af,B,bg,dis,rfl⟩ := mem_join.mp hs
    obtain ⟨C,ca,cr⟩ := h.2 A af
    obtain ⟨D,db,dl⟩ := g.2 B bg
    exact ⟨C ∪ D,union_subset_union ca db,
      mem_join.mpr ⟨C,cr,D,dl,Disjoint.mono ca db dis,rfl⟩⟩

theorem Retains.biUnion {I : Type} {V : Finset I} {f g : I → Collection}
    (h : ∀ i ∈ V, Retains (f i) (g i)) :
    Retains (V.biUnion f) (V.biUnion g) := by
  constructor
  · intro S hs
    obtain ⟨i,hi,si⟩ := mem_biUnion.mp hs
    exact mem_biUnion.mpr ⟨i,hi,(h i hi).1 si⟩
  · intro S hs
    obtain ⟨i,hi,si⟩ := mem_biUnion.mp hs
    obtain ⟨T,ts,ht⟩ := (h i hi).2 S si
    exact ⟨T,ts,mem_biUnion.mpr ⟨i,hi,ht⟩⟩

theorem Retains.budget {R F : Collection} (h : Retains R F) (k : ℕ) :
    Retains (R.filter (fun S => S.card ≤ k)) (F.filter (fun S => S.card ≤ k)) := by
  refine ⟨filter_subset_filter _ h.1,fun S hs => ?_⟩
  obtain ⟨f,sk⟩ := mem_filter.mp hs
  obtain ⟨T,ts,tr⟩ := h.2 S f
  exact ⟨T,ts,mem_filter.mpr ⟨tr,(card_le_card ts).trans sk⟩⟩

theorem Retains.both {R F L G : Collection} (h : Retains R F) (g : Retains L G) :
    Retains (R ∪ L) (F ∪ G) := by
  refine ⟨union_subset_union h.1 g.1,fun S hs => ?_⟩
  rcases mem_union.mp hs with hf|hg
  · obtain ⟨A,ha,r⟩ := h.2 S hf
    exact ⟨A,ha,mem_union_left _ r⟩
  · obtain ⟨A,ha,r⟩ := g.2 S hg
    exact ⟨A,ha,mem_union_right _ r⟩

def splitPivot (W U : Mask) (K : ℕ) (j : Cut) : Collection :=
  (table W (outside U j) full zero K 0).biUnion fun s =>
    let F (v : Bool) := sparse (rest W s.2.1 j v) (inside U j) zero (K - s.1.card) 0
    (join (F true) (F false)).image (fun B => s.1 ∪ B)

def pivots (W U : Mask) (k T : ℕ) (J : Finset Cut) : Collection :=
  (J.powerset.biUnion fun D => sparse W U (charge J D) k (J.card*(T-1))) ∪
  ((J.biUnion (splitPivot W U (k-T))).filter fun S => S.card ≤ k)

theorem sparse_retains {W U : Mask} {c : Price} {K E : ℕ} (pos : ∀ d ∈ U, 0 < d) :
    Retains (sparse W U c K E) (finish W (table W U full c K E)) :=
  ⟨sparse_sub pos,fun _ => sparse_complete⟩

theorem pivots_retains {W U : Mask} {k T : ℕ} {J : Finset Cut} (pos : ∀ d ∈ U, 0 < d) :
    Retains (pivots W U k T J) (portfolio W U k T J) := by
  apply Retains.both
  · exact Retains.biUnion fun _ _ => sparse_retains pos
  · apply Retains.budget
    refine Retains.biUnion fun j _ => ?_
    have h : ∀ d ∈ inside U j, 0 < d := fun d hd => pos _ (mem_filter.mp hd).1
    exact Retains.biUnion fun s _ =>
      Retains.map_union (Retains.join (sparse_retains h) (sparse_retains h)) s.1

theorem pivot_minimal {W U : Mask} {k T : ℕ} {J : Finset Cut} (pos : ∀ d ∈ U, 0 < d) :
    minimal (pivots W U k T J) = minimal (portfolio W U k T J) :=
  (pivots_retains pos).min_eq

end Erdos1189.Grid
