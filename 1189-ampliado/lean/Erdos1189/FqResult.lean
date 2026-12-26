import Erdos1189.FqSafe
import Erdos1189.FnSeparate

namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

variable {k x n j q L : ℕ} {S A D H : Mask} {c : Piece → ℕ}
    {a : Grid.Choice} {o : Option ℕ}

/-! The two-zone branch is unchanged. For completeness normalize a
whole witness first. The normalization is allowed to change branches,
and is done separately for the chosen deletion flag. -/
def guardedCenters (k : ℕ) (D H : Mask) :=
  (centerKeys k D).biUnion fun c =>
    (safeMarks k D c).biUnion fun a => answers D H D a

def guardedFlags (k : ℕ) (D H : Mask) := guardedCenters k D H ∪ forkAnswers k D H

theorem guarded_part (k : ℕ) (D H : Mask) :
    guardedCenters k D H ⊆ centerAnswers k D H := by
  intro o h
  obtain ⟨c,m,h⟩ := mem_biUnion.mp h
  obtain ⟨a,p,h⟩ := mem_biUnion.mp h
  have v := (mem_safeMarks.mp p).2
  rw [valMarks_eq] at v
  obtain ⟨e,j,t⟩ := mem_biUnion.mp v
  exact mem_biUnion.mpr ⟨c,m,mem_biUnion.mpr ⟨e,j,mem_biUnion.mpr ⟨a,t,h⟩⟩⟩

theorem guarded_complete (h : totalAnswer D H o) : o ∈ guardedFlags k D H := by
  obtain ⟨a,ha,sol,t⟩ := separate_total h
  rcases Erdos1189.Fixed.dichotomy k D a with ⟨c,u⟩|r
  · obtain ⟨hc,e,he,v⟩ := center_batch ha u
    have q : separated D (narrow D a) :=
      separated_restrict t Subset.rfl (fun _ m => narrow_on a m)
    have z : narrow D a ∈ valMarks k D (narrow (pieces k D) c) := by
      rw [valMarks_eq]
      exact mem_biUnion.mpr ⟨e,he,v⟩
    exact mem_union_left _ (mem_biUnion.mpr ⟨_,hc,mem_biUnion.mpr ⟨_,
      mem_safeMarks.mpr ⟨q,z⟩,mem_answers.mpr ⟨h.1,
        lift_hits Subset.rfl (fun _ m => narrow_on a m) sol⟩⟩⟩)
  exact mem_union_right _ (fork_complete h.1 ha sol r)

theorem guarded_eq (k : ℕ) (D H : Mask) :
    guardedFlags k D H = scanOn k D H := by
  refine Subset.antisymm (union_subset_union (guarded_part _ _ _) Subset.rfl) ?_
  exact fun _ h => guarded_complete (scanOn_iff.mp h)

def onSide (H O S : Mask) (a : Grid.Choice) :=
  ∃ b ∈ allMarks S, Solves H (O ∪ S) (mergeMarks O a b)

def ready (k : ℕ) (D H : Mask) :=
  (∃ c ∈ centerKeys k D, ∃ a ∈ safeMarks k D c, Solves H D a) ∨
    ∃ i ∈ pieces k D, ∃ r ∈ range (i.1+1), ∃ P ∈ parts k D i,
      let B := block k D i
      let O := D \ B
      let G := focus H i.1 r
      ∃ a ∈ allMarks O, onSide G O P a ∧ onSide (H \ G) O (B \ P) a

theorem ready_iff : ready k D H ↔ none ∈ guardedFlags k D H := by
  simp only [ready,onSide,guardedFlags,guardedCenters,forkAnswers,splitAnswers,
    sideAnswers,mem_union,mem_biUnion,mem_inter,mem_answers,probe_none,kept_none,true_and]

def safeScan (k : ℕ) (D : Mask) :=
  let H := range (period D)
  if ready k D H then guardedFlags k D H else ∅

theorem safe_eq : safeScan = scan := by
  funext k D
  simp only [safeScan,scan,ready_iff,guarded_eq]
  split
  · rfl
  next v =>
    symm
    apply eq_empty_of_forall_notMem
    intro o m
    obtain ⟨_,a,r,u⟩ := scanOn_iff.mp m
    apply v
    exact scanOn_iff.mpr ⟨probe_none _,a,r,fun z hz => by
      obtain ⟨i,h,e⟩ := u _ hz
      exact ⟨i,by rw [kept_none]; exact (mem_filter.mp h).1,e⟩⟩

theorem safe_ok : FixedTest safeScan := by rw [safe_eq]; exact scan_ok

end
end Erdos1189.Fixed
