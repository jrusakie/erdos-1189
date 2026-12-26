import Erdos1189.ThinSet
/-! Compress a critical projected block to one row. The option type keeps the
new row distinct even if its trace duplicates an old one. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}

def collapse (S : I → Finset J) (R : Finset I) : Option I → Finset J
  | none => R.biUnion S
  | some i => S i

def pack (R B : Finset I) :=
  ((B \ R).image some) ∪ (if R ⊆ B then {none} else ∅)

theorem mem_some {i : I} : some i ∈ pack R B ↔ i ∈ B ∧ i ∉ R := by
  by_cases e : R ⊆ B <;> simp [pack,e]

theorem mem_none : none ∈ pack R B ↔ R ⊆ B := by
  by_cases e : R ⊆ B <;> simp [pack,e]

theorem pack_strict (u : R ⊆ A) (b : B ⊂ A) : pack R B ⊂ pack R A := by
  constructor
  · rintro (_|i)
    · exact fun _ => mem_none.mpr u
    · exact fun h => mem_some.mpr ⟨b.1 (mem_some.mp h).1,(mem_some.mp h).2⟩
  · intro l
    apply b.2
    intro i m
    by_cases q : i ∈ R
    · exact mem_none.mp (l (mem_none.mpr u)) q
    · exact (mem_some.mp (l (mem_some.mpr ⟨m,q⟩))).1

theorem unpack {L : Finset (Option I)} (u : R ⊆ A) (n : R.Nonempty) (s : L ⊂ pack R A) :
    ∃ B ⊂ A, pack R B = L := by
  let B := A.filter fun i => some i ∈ L ∨ (i ∈ R ∧ none ∈ L)
  have e : pack R B = L := by
    ext z
    cases z with
    | none =>
      rw [mem_none]
      constructor
      · intro w
        obtain ⟨i,m⟩ := n
        exact ((mem_filter.mp (w m)).2.resolve_left
          fun l => (mem_some.mp (s.1 l)).2 m).2
      · exact fun h i m => mem_filter.mpr ⟨u m,Or.inr ⟨m,h⟩⟩
    | some i =>
      rw [mem_some]
      constructor
      · exact fun h => (mem_filter.mp h.1).2.resolve_right fun k => h.2 k.1
      · intro h
        obtain ⟨a,b⟩ := mem_some.mp (s.1 h)
        exact ⟨mem_filter.mpr ⟨a,Or.inl h⟩,b⟩
  refine ⟨B,⟨filter_subset _ _,fun h => ?_⟩,e⟩
  have g : B = A := Subset.antisymm (filter_subset _ _) h
  exact s.2 (by rw [←e,g])

def Gap (D : J → Finset ℕ) (S : I → Finset J) (U T : Finset J) (B R : Finset I)
    (a : I → J → ℕ) (y : J → ℕ) :=
  (∀ j ∈ U \ T, y j ∈ D j) ∧ ∀ i ∈ B \ R, ¬Reads S (U \ T) y (a i) i

variable {a : I → J → ℕ} {y : J → ℕ}

theorem lit (g : T ⊆ U)
    (c : Core D S T R) (f : Full D S U B a) (l : Gap D S U T B R a y) :
    ∀ i ∈ R, i ∈ B ∧ Reads S (U \ T) y (a i) i := by
  let Q := R.filter fun i => i ∈ B ∧ Reads S (U \ T) y (a i) i
  have win : Win D S T Q := by
    refine ⟨a,fun i h j m => f.1 _ (mem_filter.mp h).2.1 j (g m),fun x r => ?_⟩
    let z := fun j => if j ∈ T then x j else y j
    have d : ∀ j ∈ U, z j ∈ D j := by
      intro j m
      unfold z
      split
      · exact r _ (by assumption)
      · exact l.1 _ (mem_sdiff.mpr ⟨m,by assumption⟩)
    obtain ⟨i,m,w⟩ := f.2 z d
    have h : Reads S (U \ T) y (a i) i := by
      intro j t u
      obtain ⟨m,k⟩ := mem_sdiff.mp t
      simpa only [z,ite_eq_right k] using w j m u
    have e : i ∈ R := by_contradiction fun n => l.2 i (mem_sdiff.mpr ⟨m,n⟩) h
    refine ⟨i,mem_filter.mpr ⟨e,m,h⟩,fun j m r => ?_⟩
    simpa only [z,ite_eq_left m] using w j (g m) r
  have sub : R ⊆ Q := by_contradiction fun n => c.2 Q ⟨filter_subset _ _,n⟩ win
  exact fun i m => (mem_filter.mp (sub m)).2

end
end Erdos1189.Incidence
