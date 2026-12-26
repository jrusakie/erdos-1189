import Erdos1189.FaTrace
import Erdos1189.FbBill

/-! A support is a set of labels. We include all increasing prefixes
of each placement and allow ignoring any one of its labels. The
complete scanned list is charged even if a loop has no visits. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

def prefixes (S : Mask) : Finset Mask := insert ∅ (S.image fun d => S.filter (· ≤ d))

def singles (S : Mask) : Finset Mask := insert S (S.image fun d => S.erase d)

def Visit.supports (k : ℕ) (D : Mask) : Visit → Finset Mask
  | .centered _ _ _ => prefixes D
  | .exterior i _ _ _ => prefixes (D \ block k D i)
  | .localTrial i _ P _ left _ =>
    let I := block k D i
    let O := D \ I
    let S := if left then P else I \ P
    prefixes S ∪ ((prefixes S).image fun A => O ∪ A)

def footprint (k : ℕ) (D : Mask) : Finset Mask :=
  (insert D ((tracedScan k D).visits.toFinset.biUnion (Visit.supports k D))).biUnion singles

namespace Fj

def family (k : ℕ) (D : Mask) (i : Piece) : Finset Mask :=
  let I := block k D i
  let O := D \ I
  prefixes O ∪ (I.powerset ∪
    ((I.powerset.filter fun A => threshold k ≤ (I \ A).card).image fun A => O ∪ A))

def bases (k : ℕ) (D : Mask) : Finset Mask :=
  prefixes D ∪ (pieces k D).biUnion (family k D)

end Fj

def outline (k : ℕ) (D : Mask) : Finset Mask := (Fj.bases k D).biUnion singles

theorem mem_outline {k : ℕ} {D A : Mask} :
    A ∈ outline k D ↔ ∃ B, A ∈ singles B ∧
      (B ∈ prefixes D ∨ ∃ i ∈ pieces k D,
        B ∈ prefixes (D \ block k D i) ∨ B ⊆ block k D i ∨
        ∃ C ⊆ block k D i, threshold k ≤ (block k D i \ C).card ∧
          B = (D \ block k D i) ∪ C) := by
  simp only [outline,Fj.bases,Fj.family,mem_biUnion,mem_union,mem_powerset,
    mem_image,mem_filter]
  constructor
  · rintro ⟨B,h,a⟩
    refine ⟨B,a,?_⟩
    rcases h with p | ⟨i,hi,p|p|⟨C,⟨c,d⟩,eq⟩⟩
    · exact .inl p
    · exact .inr ⟨i,hi,.inl p⟩
    · exact .inr ⟨i,hi,.inr (.inl p)⟩
    · exact .inr ⟨i,hi,.inr (.inr ⟨C,c,d,eq.symm⟩)⟩
  rintro ⟨B,a,h⟩
  refine ⟨B,?_,a⟩
  rcases h with p | ⟨i,hi,p|p|⟨C,c,d,eq⟩⟩
  · exact .inl p
  · exact .inr ⟨i,hi,.inl p⟩
  · exact .inr ⟨i,hi,.inr (.inl p)⟩
  · exact .inr ⟨i,hi,.inr (.inr ⟨C,⟨c,d⟩,eq.symm⟩)⟩

end
end Erdos1189.Fixed
