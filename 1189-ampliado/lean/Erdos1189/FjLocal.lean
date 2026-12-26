import Erdos1189.FjCard

/-! In high ranks only prefixes of the list and of exteriors
can survive. The count here includes their one-label deletions. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

variable {k N j : ℕ} {D A : Mask}

namespace Fj

def lines (k : ℕ) (D : Mask) : Finset Mask :=
  prefixes D ∪ (pieces k D).biUnion fun i => prefixes (D \ block k D i)

theorem lines_subset (h : A ∈ lines k D) : A ⊆ D := by
  rcases mem_union.mp h with p | m
  · exact prefixes_subset p
  obtain ⟨_,_,a⟩ := mem_biUnion.mp m
  exact (prefixes_subset a).trans sdiff_subset

theorem lines_card (k : ℕ) (c : D.card ≤ N) : (lines k D).card ≤ (N+1)^2 := by
  have pi : (pieces k D).card ≤ N := card_image_le.trans c
  have u (i : Piece) (_ : i ∈ pieces k D) :
      (prefixes (D \ block k D i)).card ≤ N+1 :=
    prefixes_card ((card_le_card sdiff_subset).trans c)
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add (prefixes_card c)
    ((union_bound u).trans (Nat.mul_le_mul_right _ pi))).trans_eq ?_
  ring

theorem high_lines (s : D ⊆ Icc 1 (4*k)) (e : D.card ≤ edge k)
    (t : 40 * cutoff k < threshold k) (v : 200 * threshold k < k)
    (l : 3*k ≤ 3*j+threshold k) :
    (outline k D).filter (fun A => j ≤ A.card) ⊆ (lines k D).biUnion singles := by
  intro A h
  obtain ⟨m,size⟩ := mem_filter.mp h
  obtain ⟨B,hB,cases⟩ := mem_outline.mp m
  have b := size.trans (card_le_card (singles_subset hB))
  refine mem_biUnion.mpr ⟨B,?_,hB⟩
  rcases cases with p | ⟨i,hi,p|q|⟨C,c,d,eq⟩⟩
  · exact mem_union_left _ p
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,p⟩)
  · have u := (card_le_card q).trans (block_card_le s)
    omega
  · rw [eq] at b
    have u := b.trans (card_union_le _ _)
    have sub : block k D i ⊆ D := filter_subset _ _
    rw [card_sdiff_of_subset sub] at u
    rw [card_sdiff_of_subset c] at d
    have bc := card_le_card sub
    unfold edge at e
    omega

end Fj

theorem outline_high (s : D ⊆ Icc 1 (4*k)) (c : D.card ≤ N) (e : D.card ≤ edge k)
    (t : 40 * cutoff k < threshold k) (v : 200 * threshold k < k)
    (l : 3*k ≤ 3*j+threshold k) :
    ((outline k D).filter (fun A => j ≤ A.card)).card ≤ (N+2)^3 := by
  refine (card_le_card (Fj.high_lines s e t v l)).trans ?_
  refine (Fj.deleted_card (fun _ h => Fj.lines_subset h) c).trans ?_
  refine (Nat.mul_le_mul_right _ (Fj.lines_card k c)).trans ?_
  rw [←pow_succ]
  exact Nat.pow_le_pow_left (by omega) _

end
end Erdos1189.Fixed
