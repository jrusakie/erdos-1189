import Erdos1189.GcSide
import Erdos1189.GcRoles

namespace Erdos1189.Fixed.Gc
open Finset Grid
open scoped Classical

variable {k n p r : ℕ} {D O P Q H B : Mask} {o : Option ℕ}
    {a : Grid.Choice} {F : Votes} {v : Bool}

def join (n p r : ℕ) (D B P : Mask) (F : Votes) :=
  let O := D \ B
  rows O range fun a =>
    let left := side n p r true O P a F
    if left = ∅ then ∅ else left ∩ side n p r false O (B \ P) a F

theorem mem_join :
    o ∈ join n p r D B P F ↔
      ∃ a ∈ allMarks (D \ B), o ∈ side n p r true (D \ B) P a F ∧
        o ∈ side n p r false (D \ B) (B \ P) a F := by
  simp only [join,rows_eq,allMarks,mem_biUnion]
  congr! 2 with a
  by_cases h : side n p r true (D \ B) P a F = ∅ <;> simp [h]

def routed (k n : ℕ) (D : Mask) (F : Votes) :=
  (pieces k D).biUnion fun i => (Ico 1 i.1).biUnion fun r =>
    roles k D i fun P => join n i.1 r D (block k D i) P F

theorem mem_routed :
    o ∈ routed k n D F ↔ ∃ i ∈ pieces k D, ∃ r ∈ Ico 1 i.1, ∃ P ∈ parts k D i,
      o ∈ join n i.1 r D (block k D i) P F := by
  simp only [routed,mem_biUnion,roles_eq]

theorem routed_ok (f : F ⊆ probes D) (h : o ∈ routed k n D F) :
    o ∈ F ∧ o ∈ forkAnswers k D (range n) := by
  obtain ⟨i,hi,r,hr,P,hP,m⟩ := mem_routed.mp h
  obtain ⟨b,hb,l,t⟩ := mem_join.mp m
  obtain ⟨g,L⟩ := side_ok f l
  have R := (side_ok f t).2
  rw [(zones n i.1 r).1] at L
  rw [(zones n i.1 r).2] at R
  exact ⟨g,mem_biUnion.mpr ⟨i,hi, mem_biUnion.mpr ⟨r,mem_range.mpr
    (Nat.lt_succ_of_lt (mem_Ico.mp hr).2),mem_biUnion.mpr ⟨P,hP,
      mem_biUnion.mpr ⟨b,hb,mem_inter.mpr ⟨L,R⟩⟩⟩⟩⟩⟩

theorem routed_full (u : o ∈ F) (ha : Regular D a)
    (w : Solves (range n) (kept D o) a) (hf : fork k D a) :
    o ∈ routed k n D F := by
  obtain ⟨i,hi,r,_,hp,hq⟩ := hf
  have z : 0 < threshold k := Nat.zero_lt_one.trans_le (Nat.le_add_right _ _)
  have cut : r ∈ Ico 1 i.1 := by
    obtain ⟨d,m⟩ := card_pos.mp (z.trans_le hp)
    obtain ⟨e,l⟩ := card_pos.mp (z.trans_le hq)
    have w : ¬ a e % i.1 < r := fun t =>
      (mem_sdiff.mp l).2 (mem_filter.mpr ⟨(mem_sdiff.mp l).1,t⟩)
    exact mem_Ico.mpr ⟨Nat.zero_le _ |>.trans_lt (mem_filter.mp m).2,
      (not_lt.mp w).trans_lt (Nat.mod_lt _ (pieces_pos hi))⟩
  have hm : smallSide (block k D i) a i.1 r ∈ parts k D i :=
    mem_parts.mpr ⟨filter_subset _ _,hp,hq⟩
  have he : Regular (D \ block k D i) a := fun d hd => ha d (mem_sdiff.mp hd).1
  refine mem_routed.mpr ⟨i,hi,r,cut,_,hm,mem_join.mpr ⟨_,narrow_marks he,?_,?_⟩⟩
  · refine side_full u ha w (filter_subset _ _) (filter_subset _ _)
      (fun _ hd => pieces_dvd hd) ?_
    intro d hd
    simp [smallSide,toward,hd]
  refine side_full u ha w sdiff_subset (filter_subset _ _) (fun _ hd => pieces_dvd hd) ?_
  intro d hd
  simp [smallSide,toward,hd]

end Erdos1189.Fixed.Gc
