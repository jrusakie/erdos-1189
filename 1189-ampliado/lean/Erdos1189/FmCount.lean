import Erdos1189.FmExtend

/-! The old batch indices are reconstructed only here, from a completed
assignment. The equality holds for all center functions. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

theorem valMarks_eq (k : ℕ) (D : Mask) (c : Piece → ℕ) :
    valMarks k D c = (errors k D).biUnion (batch k D c) := by
  ext a
  rw [mem_valMarks,mem_biUnion]
  constructor
  · rintro ⟨⟨reg,budget⟩,zero⟩
    let E (i : Piece) := (block k D i).filter fun d => a d % i.1 ≠ c i
    refine ⟨narrow (pieces k D) E, narrow_mem ?_, ?_⟩
    · intro i hi
      exact mem_slips.mpr ⟨filter_subset _ _,budget i⟩
    have mem : narrow D a ∈ batch k D c (narrow (pieces k D) E) := by
      refine narrow_mem fun d hd => mem_filter.mpr ⟨mem_range.mpr (reg d hd),?_⟩
      rw [narrow_on E (show tag k d ∈ pieces k D from mem_image_of_mem _ hd)]
      simp [E,block,hd]
    rwa [Fm.narrow_self zero] at mem
  rintro ⟨e,he,ha⟩
  refine ⟨⟨batch_regular ha,?_⟩,fun _ hd => Fm.cube_zero ha hd⟩
  intro i
  by_cases hi : i ∈ pieces k D
  · unfold Fm.spent
    rw [batch_errors he ha hi]
    exact (mem_slips.mp (cube_on he i hi)).2
  have empty : block k D i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro d hd
    exact hi (mem_image.mpr ⟨d,(mem_filter.mp hd).1,(mem_filter.mp hd).2⟩)
  simp [Fm.spent,empty]

end
end Erdos1189.Fixed
