import Erdos1189.Ascent
import Erdos1189.Windows

/-! A dual obstruction at a specified height. A short covering family
blocks its whole upper cone. A losing family excludes its whole lower
cone. Neither kind of certificate requires a list of all covers.
-/
namespace Erdos1189.Transport
open Finset Grid
variable {A B U : Mask} {d b k x : ℕ} {P N : Collection}

def blockedBy (P : Collection) (A : Mask) : Prop := ∃ B ∈ P, Leads B A
def excludedBy (N : Collection) (A : Mask) : Prop := ∃ D ∈ N, Leads A D

instance (P A) : Decidable (blockedBy P A) := by unfold blockedBy; infer_instance
instance (N A) : Decidable (excludedBy N A) := by unfold excludedBy; infer_instance

def OpenAt (k : ℕ) (U : Mask) (P : Collection) (A : Mask) :=
  A ⊆ U ∧ A.card = k ∧ ¬blockedBy P A

instance (k U P A) : Decidable (OpenAt k U P A) := by unfold OpenAt; infer_instance

def Rim (k : ℕ) (U : Mask) (P : Collection) (A : Mask) :=
  OpenAt k U P A ∧ ∀ B, OpenAt k U P B → Leads A B → B = A

def Positive (k : ℕ) (P : Collection) :=
  ∀ C ∈ P, IsCoveringSet C ∧ C.card < k

def Negative (N : Collection) :=
  ∀ C ∈ N, (∀ a ∈ C, 1 < a) ∧ ¬IsCoveringSet C

def Screen (k : ℕ) (U : Mask) (P N : Collection) :=
  ∀ A, OpenAt k U P A → excludedBy N A

theorem blockedBy.trans (h : blockedBy P A) (g : Leads A B) : blockedBy P B := by
  obtain ⟨C,c,f⟩ := h
  exact ⟨C,c,f.trans g⟩

theorem Leads.excluded (g : Leads A B) (h : excludedBy N B) : excludedBy N A := by
  obtain ⟨C,c,f⟩ := h
  exact ⟨C,c,g.trans f⟩

theorem Positive.open_of (p : Positive k P) (ir : IsIrreducibleCoveringSet A)
    (c : A.card = k) (s : A ⊆ U) : OpenAt k U P A := by
  refine ⟨s,c,?_⟩
  rintro ⟨C,m,h⟩
  exact (p _ m).2.ne ((same_degree h ir (p _ m).1).trans c)

theorem Negative.miss (n : Negative N) (h : excludedBy N A) : ¬IsCoveringSet A := by
  obtain ⟨C,m,g⟩ := h
  exact fun w => (n _ m).2 (g.cover w (n _ m).1)

theorem screen_sound (p : Positive k P) (n : Negative N) (ok : Screen k U P N)
    (ir : IsIrreducibleCoveringSet A) (c : A.card = k) (s : A ⊆ U) : False :=
  n.miss (ok _ (p.open_of ir c s)) ir.1

theorem to_rim (valid : ∀ a ∈ U, 1 < a) (h : OpenAt k U P A) :
    ∃ B, Rim k U P B ∧ Leads A B := by
  let upper := fun D => U.powerset.filter fun E => OpenAt k U P E ∧ Leads D E
  have self (D) (o : OpenAt k U P D) : D ∈ upper D :=
    mem_filter.mpr ⟨mem_powerset.mpr o.1,o,sub_leads Subset.rfl⟩
  obtain ⟨B,hb,mn⟩ := exists_min_image (upper A) (fun D => (upper D).card) ⟨_,self _ h⟩
  obtain ⟨_,ob,ab⟩ := mem_filter.mp hb
  refine ⟨B,⟨ob,fun E e be => ?_⟩,ab⟩
  have sub : upper E ⊆ upper B := by
    intro D m
    obtain ⟨md,od,ed⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨md,od,be.trans ed⟩
  have eq := eq_of_subset_of_card_le sub (mn E
    (mem_filter.mpr ⟨mem_powerset.mpr e.1,e,ab.trans be⟩))
  exact (mem_filter.mp (show B ∈ upper E from eq.symm ▸ self _ ob)).2.2.antisymm be
    (fun a ha => valid a (e.1 ha))

theorem screen_rim (valid : ∀ a ∈ U, 1 < a) :
    Screen k U P N ↔ ∀ A, Rim k U P A → excludedBy N A := by
  refine ⟨fun h A m => h A m.1,fun t A o => ?_⟩
  obtain ⟨B,b,g⟩ := to_rim valid o
  exact g.excluded (t _ b)

theorem screen_exact (valid : ∀ a ∈ U, 1 < a) :
    (¬∃ A ⊆ U, IsIrreducibleCoveringSet A ∧ A.card = k) ↔
      ∃ P N, Positive k P ∧ Negative N ∧ Screen k U P N := by
  classical
  constructor
  · intro no
    let P := U.powerset.filter fun A => IsCoveringSet A ∧ A.card < k
    let N := U.powerset.filter (Rim k U P)
    have pos : Positive k P := fun _ h => (mem_filter.mp h).2
    refine ⟨P,N,pos,?_,(screen_rim valid).mpr ?_⟩
    · intro A h
      have o := (mem_filter.mp h).2.1
      refine ⟨fun d e => valid d (o.1 e),fun c => ?_⟩
      obtain ⟨B,s,ir⟩ := reduce_to_irreducible c
      have ne : B.card ≠ k := fun e => no ⟨B,s.trans o.1,ir,e⟩
      have b : B ∈ P := mem_filter.mpr ⟨mem_powerset.mpr (s.trans o.1),
        ir.1,lt_of_le_of_ne ((card_le_card s).trans o.2.1.le) ne⟩
      exact o.2.2 ⟨B,b,sub_leads s⟩
    · exact fun A a => ⟨A,mem_filter.mpr ⟨mem_powerset.mpr a.1.1,a⟩,sub_leads Subset.rfl⟩
  · rintro ⟨P,N,p,n,r⟩ ⟨A,s,i,e⟩
    exact screen_sound p n r i e s

theorem dual_minimum (k x : ℕ) :
    IsLeast (largestModulus k) x ↔ x ∈ largestModulus k ∧
    ∃ P N, Positive k P ∧ Negative N ∧ Screen k (pool (x-1)) P N := by
  have v (a) (ha : a ∈ pool (x-1)) : 1 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
  rw [← screen_exact v]
  constructor
  · rintro ⟨m,l⟩
    refine ⟨m,?_⟩
    rintro ⟨A,s,i,c⟩
    have g := isGreatest_max' A i.1.nonempty
    have e := mem_Icc.mp (mem_filter.mp (s g.1)).1
    have := l (show _ ∈ largestModulus k from ⟨A,i,c,g⟩)
    omega
  · rintro ⟨m,h⟩
    refine ⟨m,?_⟩
    rintro y ⟨A,i,c,g⟩
    by_contra! less
    exact h ⟨A,pool_mem i (fun _ z => (g.2 z).trans (by omega)),i,c⟩

end Erdos1189.Transport
