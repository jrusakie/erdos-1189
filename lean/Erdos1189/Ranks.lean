import Erdos1189.Signature

/-! No residues or selected moduli in a state. Keep a smaller record
when it has no more matches on either side at the same cardinality. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A U : Mask} {d k : ℕ} {P N : Collection} {s t u : Signature}

def Below (s t : Signature) :=
  s.1 = t.1 ∧ s.2.1 ≤ t.2.1 ∧ s.2.2.1 ⊆ t.2.2.1 ∧ s.2.2.2 ⊆ t.2.2.2
instance (s t) : Decidable (Below s t) := by unfold Below; infer_instance

theorem self_below (s : Signature) : Below s s := ⟨rfl,le_rfl,Subset.rfl,Subset.rfl⟩

theorem Below.trans (h : Below s t) (g : Below t u) : Below s u :=
  ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.1.trans g.2.2.1,h.2.2.2.trans g.2.2.2⟩

theorem Below.advance (h : Below s t) (P N : Collection) (d : ℕ) :
    Below (Transport.advance P N d s) (Transport.advance P N d t) := by
  refine ⟨congrArg (· + 1) h.1,Nat.add_le_add_left h.2.1 d,?_,?_⟩
  · intro C m
    obtain ⟨e,g|⟨q,a,b,c⟩⟩ := mem_filter.mp m
    · exact mem_filter.mpr ⟨e,Or.inl (h.2.2.1 g)⟩
    · exact mem_filter.mpr ⟨e,Or.inr ⟨q,a,b,h.2.2.1 c⟩⟩
  · intro D m
    obtain ⟨e,q,a,b,c⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨e,q,a,b,h.2.2.2 c⟩

theorem Below.unanswered (h : Below s t) (u : Transport.unanswered k P N t) :
    Transport.unanswered k P N s :=
  ⟨h.1.trans u.1,u.2.1.mono_right h.2.2.1,u.2.2.mono_right h.2.2.2⟩

def pareto (S : Finset Signature) :=
  S.filter fun s => ∀ t ∈ S, Below t s → Below s t

theorem representative {S : Finset Signature} (m : s ∈ S) :
    ∃ t ∈ pareto S, Below t s := by
  let L := fun u => S.filter fun t => Below t u
  obtain ⟨u,mu,minU⟩ := exists_min_image (L s) (fun u => (L u).card)
    ⟨s,mem_filter.mpr ⟨m,self_below _⟩⟩
  obtain ⟨us,b⟩ := mem_filter.mp mu
  refine ⟨u,mem_filter.mpr ⟨us,fun t mt h => ?_⟩,b⟩
  have sub : L t ⊆ L u := by
    intro v hv
    obtain ⟨mv,r⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mv,r.trans h⟩
  have eq := eq_of_subset_of_card_le sub (minU _ (mem_filter.mpr ⟨mt,h.trans b⟩))
  exact (mem_filter.mp (show u ∈ L t from eq.symm ▸ (show u ∈ L u from
    mem_filter.mpr ⟨us,self_below _⟩))).2

def ranks (P N : Collection) : List ℕ → Finset Signature
  | [] => {summary P N ∅}
  | d :: l =>
    let S := ranks P N l
    pareto (S ∪ S.image (advance P N d))

theorem ranks_correct (P N : Collection) {l : List ℕ} (h : l.Nodup) :
    (∀ s ∈ ranks P N l, ∃ A ⊆ l.toFinset, s = summary P N A) ∧
    (∀ A ⊆ l.toFinset, ∃ s ∈ ranks P N l, Below s (summary P N A)) := by
  induction l with
  | nil =>
    simp only [ranks,mem_singleton,List.toFinset_nil,subset_empty]
    exact ⟨fun s e => ⟨∅,rfl,e⟩,by rintro A rfl; exact ⟨_,rfl,self_below _⟩⟩
  | cons d l ih =>
    obtain ⟨hd,nod⟩ := List.nodup_cons.mp h
    obtain ⟨sound,complete⟩ := ih nod
    have nd : d ∉ l.toFinset := by simpa using hd
    rw [ranks,List.toFinset_cons]
    constructor
    · intro s hs
      rcases mem_union.mp (mem_filter.mp hs).1 with e|e
      · obtain ⟨A,t,g⟩ := sound s e
        exact ⟨A,t.trans (subset_insert _ _),g⟩
      · obtain ⟨t,m,rfl⟩ := mem_image.mp e
        obtain ⟨A,g,rfl⟩ := sound t m
        exact ⟨_,insert_subset_insert d g,advance_eq P N (fun h => nd (g h))⟩
    · intro A sub
      by_cases m : d ∈ A
      · have sa : A.erase d ⊆ l.toFinset := by
          intro a e
          obtain ⟨ne,t⟩ := mem_erase.mp e
          exact (mem_insert.mp (sub t)).resolve_left ne
        obtain ⟨s,ms,g⟩ := complete _ sa
        obtain ⟨t,mt,bt⟩ := representative
          (mem_union_right (ranks P N l) (mem_image_of_mem (advance P N d) ms))
        have v := bt.trans (g.advance P N d)
        rw [advance_eq _ _ (notMem_erase _ _),insert_erase m] at v
        exact ⟨t,mt,v⟩
      · have sa : A ⊆ l.toFinset := by
          intro a e
          exact (mem_insert.mp (sub e)).resolve_left (by rintro rfl; contradiction)
        obtain ⟨s,ms,g⟩ := complete _ sa
        obtain ⟨t,mt,bt⟩ := representative
          (mem_union_left ((ranks P N l).image (advance P N d)) ms)
        exact ⟨t,mt,bt.trans g⟩

def residual (k : ℕ) (U : Mask) (P N : Collection) :=
  (ranks P N (U.sort (· ≤ ·))).filter (unanswered k P N)

theorem residual_sound (m : s ∈ residual k U P N) :
    ∃ A, OpenAt k U P A ∧ ¬excludedBy N A ∧ s = summary P N A := by
  obtain ⟨t,g⟩ := mem_filter.mp m
  obtain ⟨A,a,rfl⟩ := (ranks_correct P N (sort_nodup _ _)).1 _ t
  rw [sort_toFinset] at a
  obtain ⟨c,b,n⟩ := (unanswered_iff _ _ _ _).mp g
  exact ⟨A,⟨a,c,b⟩,n,rfl⟩

theorem residual_complete (o : OpenAt k U P A) (n : ¬excludedBy N A) :
    ∃ s ∈ residual k U P N, s.2.1 ≤ ∑ a ∈ A, a := by
  have ok := ranks_correct P N (sort_nodup U (· ≤ ·))
  rw [sort_toFinset] at ok
  obtain ⟨s,m,b⟩ := ok.2 _ o.1
  exact ⟨s,mem_filter.mpr ⟨m,b.unanswered
    ((unanswered_iff _ _ _ _).mpr ⟨o.2.1,o.2.2,n⟩)⟩,b.2.1⟩

theorem ranks_iff : residual k U P N = ∅ ↔ Screen k U P N := by
  constructor
  · intro h A o
    by_contra n
    obtain ⟨s,m,_⟩ := residual_complete o n
    rw [h] at m
    exact notMem_empty _ m
  · intro r
    apply eq_empty_of_forall_notMem
    intro s m
    obtain ⟨A,o,n,_⟩ := residual_sound m
    exact n (r _ o)

end Erdos1189.Transport
