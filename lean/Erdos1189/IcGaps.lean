import Erdos1189.IaTask

/-! Enumerate the finite product once. Test each word against the
rows and deduplicate only the graphs of the surviving projections. -/
namespace Erdos1189.Rapid
open Finset Incidence

namespace Ic

variable {J : Type} [DecidableEq J]

def words (D : J → Finset ℕ) (U : Finset J) : Finset (∀ j ∈ U, ℕ) :=
  if ∃ j ∈ U, D j = ∅ then ∅ else U.pi D

def read (U : Finset J) (x : ∀ j ∈ U, ℕ) (j : J) : ℕ :=
  if h : j ∈ U then x j h else 0

def code (W : Finset J) (x : J → ℕ) := W.image fun j => (j,x j)

end Ic

def gaps {I J : Type} [DecidableEq I] [DecidableEq J] (D : J → Finset ℕ)
    (S : I → Finset J) (U W : Finset J) (A : Finset I) (a : I → J → ℕ) : ℕ :=
  (((Ic.words D U).filter fun x =>
    ∀ i ∈ A, ¬ ∀ j ∈ U, j ∈ S i → Ic.read U x j = a i j).image
      fun x => Ic.code W (Ic.read U x)).card

open scoped Classical

variable {I J : Type} [DecidableEq I] [DecidableEq J]
    {D : J → Finset ℕ} {S : I → Finset J} {U W : Finset J} {A : Finset I} {a : I → J → ℕ}

namespace Ic

theorem words_eq (D : J → Finset ℕ) (U : Finset J) : words D U = U.pi D := by
  unfold words
  split
  next h => exact (pi_eq_empty.mpr h).symm
  rfl

theorem words_card (D : J → Finset ℕ) (U : Finset J) :
    (words D U).card = ∏ j ∈ U, (D j).card := by rw [words_eq,card_pi]

theorem code_eq {x y : J → ℕ} : code W x = code W y ↔ ∀ j ∈ W, x j = y j := by
  constructor
  · intro eq j h
    have m : (j,x j) ∈ code W x := mem_image.mpr ⟨j,h,rfl⟩
    rw [eq] at m
    obtain ⟨i,_,v⟩ := mem_image.mp m
    obtain ⟨rfl,e⟩ := Prod.mk.inj v
    exact e.symm
  intro same
  apply image_congr
  intro j hj
  exact congrArg (fun y => (j,y)) (same j hj)

omit [DecidableEq I] in
theorem code_inj (w : W ⊆ U) : Set.InjOn (code W) ↑(blanks D S U W A a) := by
  intro x hx y hy eq
  obtain ⟨u,_,_,rfl⟩ := (missed_iff w).mp hx
  obtain ⟨v,_,_,rfl⟩ := (missed_iff w).mp hy
  funext j
  by_cases h : j ∈ W
  · exact code_eq.mp eq j h
  simp [projectTo,h]

omit [DecidableEq I] in
theorem image_eq (w : W ⊆ U) :
    ((words D U).filter fun x =>
      ∀ i ∈ A, ¬ ∀ j ∈ U, j ∈ S i → read U x j = a i j).image
        (fun x => code W (read U x)) =
      (blanks D S U W A a).image (code W) := by
  rw [words_eq]
  ext G
  constructor
  · intro h
    obtain ⟨x,m,rfl⟩ := mem_image.mp h
    obtain ⟨ok,miss⟩ := mem_filter.mp m
    refine mem_image.mpr ⟨projectTo W (read U x),(missed_iff w).mpr
      ⟨read U x,?_,miss,rfl⟩,code_eq.mpr ?_⟩
    · intro j hj
      simpa only [read,dite_eq_left hj] using mem_pi.mp ok j hj
    intro j hj
    simp [projectTo,hj]
  intro h
  obtain ⟨y,m,rfl⟩ := mem_image.mp h
  obtain ⟨x,ok,miss,rfl⟩ := (missed_iff w).mp m
  refine mem_image.mpr ⟨fun j _ => x j,mem_filter.mpr ⟨mem_pi.mpr ok,?_⟩,code_eq.mpr ?_⟩
  · intro i hi cover
    apply miss i hi
    intro j hj sj
    simpa only [read,dite_eq_left hj] using cover j hj sj
  intro j hj
  simp [projectTo,read,hj,w hj]

end Ic

theorem gaps_eq (w : W ⊆ U) :
    gaps D S U W A a = (Incidence.blanks D S U W A a).card := by
  rw [gaps,Ic.image_eq w,card_image_of_injOn (Ic.code_inj w)]

end Erdos1189.Rapid
