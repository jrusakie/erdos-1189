import Erdos1189.Collision

/-! Terminating normalization and sound pruning of intermediate products. -/
namespace Erdos1189.Fusion
open Finset Grid Transport
variable {a b c : Atom} {A B C : Demand} {U : Mask} {d e r s t z j : ℕ} {F G : Family}

def fixAll (j : ℕ) : ℕ → Demand → Family
  | 0,A => if A.card ≤ j ∧ Apart A then {A} else ∅
  | k+1,A => if A.card ≤ j ∧ Apart A then {A} else (repair A).biUnion (fixAll j k)

def normal (j : ℕ) (A : Demand) := fixAll j (mass A) A

theorem normal_sound (v : ∀ i ∈ U, 1 < i) (cl : ClosedBelow U) (g : Good U A)
    (m : C ∈ fixAll j s A) : Target U j C ∧ Below A C := by
  induction s generalizing A with
  | zero =>
    rw [fixAll,choice_iff,mem_singleton] at m
    obtain ⟨e,rfl⟩ := m
    exact ⟨⟨g,e⟩,Below.refl _⟩
  | succ k ih =>
    rw [fixAll] at m
    split at m
    · obtain rfl := mem_singleton.mp m
      exact ⟨⟨g,‹_›⟩,Below.refl _⟩
    · obtain ⟨D,w,t⟩ := mem_biUnion.mp m
      obtain ⟨h,r,_⟩ := repair_step v cl g w
      obtain ⟨p,q⟩ := ih h t
      exact ⟨p,r.trans q⟩

theorem normal_complete (v : ∀ i ∈ U, 1 < i) (cl : ClosedBelow U)
    (g : Good U A) (l : Target U j B) (h : Below A B) (b : mass A ≤ s) :
    ∃ C ∈ fixAll j s A, Below C B := by
  induction s generalizing A with
  | zero =>
    by_cases cap : A.card ≤ j ∧ Apart A
    · exact ⟨A,by rw [fixAll,ite_eq_left cap]; simp,h⟩
    obtain ⟨C,m,_⟩ := repair_lift v g l h cap
    exact False.elim (Nat.not_lt_zero _ ((repair_step v cl g m).2.2.trans_le b))
  | succ k ih =>
    rw [fixAll]
    split
    · exact ⟨A,mem_singleton_self _,h⟩
    · obtain ⟨C,m,e⟩ := repair_lift v g l h ‹_›
      obtain ⟨t,_,p⟩ := repair_step v cl g m
      obtain ⟨D,w,d⟩ := ih t e (by omega)
      exact ⟨D,mem_biUnion.mpr ⟨C,m,w⟩,d⟩

def prune (F : Family) := F.filter fun A => ∀ B ∈ F, Below B A → Below A B

theorem prune_cofinal (m : A ∈ F) : ∃ B ∈ prune F, Below B A := by
  let down := fun D => F.filter (fun E => Below E D)
  obtain ⟨B,h,small⟩ := exists_min_image (down A) (fun E => (down E).card)
    ⟨A,mem_filter.mpr ⟨m,Below.refl _⟩⟩
  obtain ⟨b,t⟩ := mem_filter.mp h
  refine ⟨B,mem_filter.mpr ⟨b,?_⟩,t⟩
  intro C c r
  have sub : down C ⊆ down B := by
    intro D d
    obtain ⟨n,e⟩ := mem_filter.mp d
    exact mem_filter.mpr ⟨n,e.trans r⟩
  have eq := eq_of_subset_of_card_le sub (small C (mem_filter.mpr ⟨c,r.trans t⟩))
  exact (mem_filter.mp (show B ∈ down C from eq.symm ▸
    (show B ∈ down B from mem_filter.mpr ⟨b,Below.refl B⟩))).2

def Product (j : ℕ) (F G : Family) :=
  prune (F.biUnion fun A => G.biUnion fun B => normal j (A ∪ B))

def Describes (U : Mask) (j : ℕ) (p : Demand → Prop) (F : Family) :=
  (∀ A ∈ F, Target U j A ∧ p A) ∧
  ∀ B, Target U j B → p B → ∃ A ∈ F, Below A B

def Upward (p : Demand → Prop) := ∀ A B, Below A B → p A → p B

theorem product_rule {p q : Demand → Prop} (v : ∀ i ∈ U, 1 < i) (cl : ClosedBelow U)
    (mp : Upward p) (mq : Upward q) (f : Describes U j p F) (g : Describes U j q G) :
    Describes U j (fun A => p A ∧ q A) (Product j F G) := by
  have ok {A B} (a : A ∈ F) (b : B ∈ G) : Good U (A ∪ B) := by
    intro c m
    exact (mem_union.mp m).elim ((f.1 A a).1.1 c) ((g.1 B b).1.1 c)
  constructor
  · intro C c
    obtain ⟨A,a,m⟩ := mem_biUnion.mp (mem_filter.mp c).1
    obtain ⟨B,b,r⟩ := mem_biUnion.mp m
    obtain ⟨t,h⟩ := normal_sound v cl (ok a b) r
    exact ⟨t,mp A C (fun u w => h u (mem_union_left _ w)) (f.1 A a).2,
      mq B C (fun u w => h u (mem_union_right _ w)) (g.1 B b).2⟩
  · rintro D d ⟨u,w⟩
    obtain ⟨A,a,h⟩ := f.2 D d u
    obtain ⟨B,b,l⟩ := g.2 D d w
    obtain ⟨C,m,r⟩ := normal_complete v cl (ok a b) d (h.both l) (le_refl _)
    obtain ⟨E,e,z⟩ := prune_cofinal (show C ∈ F.biUnion
      (fun A => G.biUnion fun B => normal j (A ∪ B)) from
      mem_biUnion.mpr ⟨A,a,mem_biUnion.mpr ⟨B,b,m⟩⟩)
    exact ⟨E,e,z.trans r⟩

end Erdos1189.Fusion
