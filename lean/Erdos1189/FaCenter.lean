import Erdos1189.FaAnswers

/-! The center branch enumerates common residues and small sets of exceptions
before choosing marks. Each assignment in a batch has exactly the declared
exception set on every block. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

def centerAnswers (k : ℕ) (D H : Mask) :=
  (centerKeys k D).biUnion fun c =>
    (errors k D).biUnion fun e =>
      (batch k D c e).biUnion fun a => answers D H D a

variable {k : ℕ} {D H : Mask} {o : Option ℕ} {a : Grid.Choice}
  {c : Piece → ℕ} {e : Piece → Mask}

theorem batch_regular (ha : a ∈ batch k D c e) : Regular D a :=
  fun d hd => mem_range.mp (mem_filter.mp (cube_on ha d hd)).1

theorem batch_errors (he : e ∈ errors k D) (ha : a ∈ batch k D c e)
    {i : Piece} (hi : i ∈ pieces k D) :
    ((block k D i).filter fun d => a d % i.1 ≠ c i) = e i := by
  have sub := (mem_slips.mp (cube_on he i hi)).1
  ext d
  rw [mem_filter]
  by_cases hd : d ∈ block k D i
  · obtain ⟨hd,eq⟩ := mem_filter.mp hd
    have comp := (mem_filter.mp (cube_on ha d hd)).2
    rw [eq] at comp
    exact ⟨fun h => comp.mp h.2, fun h => ⟨mem_filter.mpr ⟨hd,eq⟩,comp.mpr h⟩⟩
  exact ⟨fun h => (hd h.1).elim, fun h => (hd (sub h)).elim⟩

theorem batch_center (hc : c ∈ centerKeys k D) (he : e ∈ errors k D)
    (ha : a ∈ batch k D c e) : center k D c a := by
  intro i hi
  refine ⟨mem_range.mp (cube_on hc i hi),?_⟩
  rw [batch_errors he ha hi]
  exact (mem_slips.mp (cube_on he i hi)).2

theorem center_batch (ha : Regular D a) (hc : center k D c a) :
    narrow (pieces k D) c ∈ centerKeys k D ∧
    ∃ e ∈ errors k D, narrow D a ∈ batch k D (narrow (pieces k D) c) e := by
  let E (i : Piece) := (block k D i).filter fun d => a d % i.1 ≠ c i
  refine ⟨narrow_mem fun i hi => mem_range.mpr (hc i hi).1,
    narrow (pieces k D) E, narrow_mem ?_, narrow_mem ?_⟩
  · intro i hi
    exact mem_slips.mpr ⟨filter_subset _ _, (hc i hi).2⟩
  intro d hd
  have hi : tag k d ∈ pieces k D := mem_image_of_mem _ hd
  refine mem_filter.mpr ⟨mem_range.mpr (ha d hd),?_⟩
  rw [narrow_on c hi, narrow_on E hi]
  simp [E, block, hd]

theorem centerAnswers_iff :
    o ∈ centerAnswers k D H ↔ o ∈ probes D ∧
      ∃ (a : Grid.Choice) (c : Piece → ℕ), Regular D a ∧ center k D c a ∧
        Solves H (kept D o) a := by
  constructor
  · intro h
    obtain ⟨c,hc,h⟩ := mem_biUnion.mp h
    obtain ⟨e,he,h⟩ := mem_biUnion.mp h
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp h
    obtain ⟨ho,sol⟩ := mem_answers.mp h
    exact ⟨ho,a,c,batch_regular ha,batch_center hc he ha,sol⟩
  rintro ⟨ho,a,c,ha,hc,sol⟩
  obtain ⟨hc',e,he,ha'⟩ := center_batch ha hc
  refine mem_biUnion.mpr ⟨_,hc',mem_biUnion.mpr ⟨e,he,
    mem_biUnion.mpr ⟨_,ha',mem_answers.mpr ⟨ho,?_⟩⟩⟩⟩
  exact lift_hits (Subset.refl _) (fun _ hd => narrow_on a hd) sol

end
end Erdos1189.Fixed
