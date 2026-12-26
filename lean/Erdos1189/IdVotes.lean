import Erdos1189.IdCore
import Erdos1189.IcGaps

namespace Erdos1189.Rapid
open Finset Incidence

variable {I J Y : Type} [DecidableEq I] [DecidableEq J] [DecidableEq Y]
    {D : J → Finset ℕ} {S : I → Finset J} {U W : Finset J} {A B R : Finset I}
    {F : Finset Y} {T : Y → Finset I} {V : Finset Y}

/-! Each requested subfamily B uses only the copies that actually
remain in it. All others can change marks, independently for each B. -/

theorem deficit_check (d : ∀ j, (D j).Nonempty) (s : W ⊆ U) (t : B ⊆ A)
    (r : ∀ i ∈ R, S i ∩ U = W) :
    Win D S U B ↔
      ∃ v ∈ texts D S U (A \ R),
        gaps D S U W (B \ R) (marks v) ≤ (B ∩ R).card := by
  have b : B \ R ⊆ A \ R := fun _ h => mem_sdiff.mpr
    ⟨t (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have l : Disjoint (B \ R) (B ∩ R) :=
    disjoint_left.mpr fun _ m h => (mem_sdiff.mp m).2 (mem_inter.mp h).2
  have e : Win D S U B ↔ deficit D S U W (B \ R) ≤ (B ∩ R).card := by
    have u := with_copies (S:=S) d s l (fun i h => by
      convert r i (mem_inter.mp h).2 using 1
      congr 2
      exact Subsingleton.elim _ _)
    convert u using 1
    apply iff_of_eq
    congr 1
    trans B \ R ∪ B ∩ R
    · exact (sdiff_union_inter B R).symm
    congr 2
    exact Subsingleton.elim _ _
  constructor
  · intro h
    obtain ⟨a,w,j⟩ := normalize d h (A \ R)
    have g : legalMarks D S U (B \ R) a := fun i m => w.1 i (mem_sdiff.mp m).1
    obtain ⟨v,p,z⟩ := extend d b g (fun i m k => j i m (mem_sdiff.mp k).1)
    refine ⟨v,p,?_⟩
    rw [gaps_eq s,same_missing s z]
    apply seats_needed s (S:=S) (fun i h => by
      convert r i (mem_inter.mp h).2 using 1
      congr 2
      exact Subsingleton.elim _ _)
    convert w using 1
    trans B \ R ∪ B ∩ R
    · congr 2
      exact Subsingleton.elim _ _
    exact sdiff_union_inter B R
  · rintro ⟨v,p,h⟩
    rw [gaps_eq s] at h
    have g : legalMarks D S U (B \ R) (marks v) :=
      fun i m => legal d p i (b m)
    exact e.mpr ((bounds_min g W).trans h)

def tally (D : J → Finset ℕ) (F : Finset Y) (S : I → Finset J)
    (U W : Finset J) (A : Finset I) (T : Y → Finset I) : Finset Y :=
  let Z := repeated S U W A
  (texts D S U (A \ Z)).biUnion fun v =>
    F.filter fun y => gaps D S U W (T y \ Z) (marks v) ≤ (T y ∩ Z).card

theorem tally_iff (d : ∀ j, (D j).Nonempty) (s : W ⊆ U) (t : ∀ y ∈ F, T y ⊆ A)
    (y : Y) : y ∈ tally D F S U W A T ↔ y ∈ F ∧ Win D S U (T y) := by
  have c := fun p : y ∈ F => deficit_check (R:=repeated S U W A) d s (t y p)
    (fun _ m => (mem_filter.mp m).2)
  rw [tally]
  simp only [mem_biUnion,mem_filter]
  constructor
  · rintro ⟨v,g,p,u⟩
    exact ⟨p,(c p).mpr ⟨v,g,u⟩⟩
  · rintro ⟨p,u⟩
    obtain ⟨v,g,z⟩ := (c p).mp u
    exact ⟨v,g,p,z⟩

end Erdos1189.Rapid
