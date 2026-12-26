import Erdos1189.GcCube
import Erdos1189.GaScore

namespace Erdos1189.Fixed.Gc
open Finset Grid
open scoped Classical

variable {k n p r : ℕ} {D O P Q H B : Mask} {o : Option ℕ}
    {a : Grid.Choice} {F : Votes} {v : Bool}

/-! The two named roles only try marks that point to their own
zones. For completeness use the cut of an actual placement. -/

def toward (p r : ℕ) (v : Bool) (z : ℕ) : Bool :=
  decide (z % p < r) == v

def zone (n p r : ℕ) (v : Bool) :=
  (range n).filter (fun z => toward p r v z = true)

def options (p r : ℕ) (v : Bool) (d : ℕ) :=
  (range d).filter (fun b => toward p r v b = true)

def side (n p r : ℕ) (v : Bool) (O P : Mask) (a : Grid.Choice) (F : Votes) :=
  rows P (options p r v) (fun b =>
    Ga.score n (toward p r v) (O ∪ P) (mergeMarks O a b) F)

theorem mem_side :
    o ∈ side n p r v O P a F ↔
      ∃ b ∈ cube P (options p r v), o ∈ F ∧ Solves (zone n p r v)
        (kept (O ∪ P) o) (mergeMarks O a b) := by
  simp only [side,rows_eq,mem_biUnion,Ga.score_eq,mem_filter,zone]

theorem zones (n p r : ℕ) :
    zone n p r true = focus (range n) p r ∧
    zone n p r false = range n \ focus (range n) p r := by
  constructor
  · ext z
    simp [zone,toward,focus]
  ext z
  simp [zone,toward,focus]
  tauto

theorem side_ok (f : F ⊆ probes D) (h : o ∈ side n p r v O P a F) :
    o ∈ F ∧ o ∈ sideAnswers D (zone n p r v) O P a := by
  obtain ⟨b,t,u,w⟩ := mem_side.mp h
  have g : b ∈ allMarks P := by
    have l : ∀ i ∈ P, b i < i :=
      fun i m => mem_range.mp (mem_filter.mp (cube_on t i m)).1
    have e : narrow P b = b := Fm.narrow_self (fun _ q => Fm.cube_zero t q)
    rw [← e]
    exact narrow_marks l
  exact ⟨u,mem_biUnion.mpr ⟨b,g,mem_answers.mpr ⟨f u,w⟩⟩⟩

theorem side_full (u : o ∈ F) (ha : Regular D a)
    (w : Solves (range n) (kept D o) a) (sub : P ⊆ B)
    (s : B ⊆ D) (dv : ∀ d ∈ B, p ∣ d)
    (rule : ∀ d ∈ B, d ∈ P ↔ toward p r v (a d) = true) :
    o ∈ side n p r v (D \ B) P (narrow (D \ B) a) F := by
  have opt : narrow P a ∈ cube P (options p r v) :=
    narrow_mem fun i m => mem_filter.mpr
      ⟨mem_range.mpr (ha i (s (sub m))),(rule i (sub m)).mp m⟩
  refine mem_side.mpr ⟨_,opt,u,?_⟩
  intro z hz
  obtain ⟨nz,c⟩ := mem_filter.mp hz
  obtain ⟨d,m,e⟩ := w z nz
  obtain ⟨hd,y⟩ := mem_filter.mp m
  by_cases b : d ∈ B
  · have inP : d ∈ P := by
      apply (rule d b).mpr
      unfold toward at c ⊢
      rw [← e,Nat.mod_mod_of_dvd _ (dv d b)]
      exact c
    refine ⟨d,mem_filter.mpr ⟨mem_union_right _ inP,y⟩,?_⟩
    rw [mergeMarks,ite_eq_right (fun g => (mem_sdiff.mp g).2 b),narrow_on a inP]
    exact e
  have m : d ∈ D \ B := mem_sdiff.mpr ⟨hd,b⟩
  refine ⟨d,mem_filter.mpr ⟨mem_union_left _ m,y⟩,?_⟩
  rw [mergeMarks,ite_eq_left m,narrow_on a m]
  exact e

end Erdos1189.Fixed.Gc
