import Erdos1189.GcCube

namespace Erdos1189.Fixed.Gc
open Finset Grid
open scoped Classical

/-! Try the two roles in a single block without storing its power set. -/

variable {o : Option ℕ}

def divide (pay : Mask → Votes) : List ℕ → Mask → Votes
  | [],P => pay P
  | d::ds,P => divide pay ds (insert d P) ∪ divide pay ds P

theorem mem_divide (pay : Mask → Votes) (ds : List ℕ) (P : Mask) :
    o ∈ divide pay ds P ↔ ∃ U, P ⊆ U ∧ U ⊆ P ∪ ds.toFinset ∧ o ∈ pay U := by
  induction ds generalizing P with
  | nil =>
    simp only [divide,List.toFinset_nil,union_empty]
    constructor
    · exact fun h => ⟨_,Subset.rfl,Subset.rfl,h⟩
    rintro ⟨U,l,r,h⟩
    rwa [Subset.antisymm l r]
  | cons d ds ih =>
    rw [divide,mem_union,ih,ih,List.toFinset_cons]
    constructor
    · rintro (⟨U,l,r,h⟩|⟨U,l,r,h⟩)
      · exact ⟨U,(subset_insert _ _).trans l,by simpa only [insert_union,
          union_insert] using r,h⟩
      exact ⟨U,l,r.trans (union_subset_union Subset.rfl (subset_insert _ _)),h⟩
    rintro ⟨U,l,r,h⟩
    by_cases hd : d ∈ U
    · exact .inl ⟨U,insert_subset hd l,by simpa only [insert_union,union_insert] using r,h⟩
    refine .inr ⟨U,l,fun i hi => ?_,h⟩
    have ne : i ≠ d := by rintro rfl; contradiction
    simpa [ne] using r hi

def roles (k : ℕ) (D : Mask) (i : Piece) (pay : Mask → Votes) :=
  let B := block k D i
  divide (fun P => if threshold k ≤ P.card ∧ threshold k ≤ (B \ P).card
    then pay P else ∅) (B.sort (· ≤ ·)) ∅

theorem roles_eq (k : ℕ) (D : Mask) (i : Piece) (pay : Mask → Votes) :
    roles k D i pay = (parts k D i).biUnion pay := by
  ext o
  simp only [roles,mem_divide,sort_toFinset,empty_subset,empty_union,true_and,
    mem_biUnion,mem_parts]
  constructor
  · rintro ⟨P,s,h⟩
    split at h
    · exact ⟨P,⟨s,by assumption⟩,h⟩
    · simp at h
  · rintro ⟨P,⟨s,g⟩,h⟩
    exact ⟨P,s,by simpa only [ite_eq_left g]⟩

end Erdos1189.Fixed.Gc
