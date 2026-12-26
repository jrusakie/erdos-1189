import Erdos1189.FjData

/-! Initial segments of the final pool. The ordering is the ordinary
order on labels, so taking a prefix after omitting labels can move the
cut to the right by at most the number omitted. -/
namespace Erdos1189.Fixed.Fk
open Finset Grid
open scoped Classical
noncomputable section

def front (U : Mask) (n : ℕ) :=
  U.filter fun d => (U.filter (· ≤ d)).card ≤ n

def shortPool (k j : ℕ) (U : Mask) :=
  front U (j+(U.card-k)+64*threshold k+1) ∪ Icc 2 (cutoff k)

variable {k j n : ℕ} {U A B D H : Mask}

theorem front_card (U : Mask) (n : ℕ) : (front U n).card ≤ n := by
  by_cases h : (front U n).Nonempty
  · have hm := (mem_filter.mp (max'_mem (front U n) h)).2
    refine le_trans (card_le_card ?_) hm
    intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp hd).1, le_max' _ d hd⟩
  rw [not_nonempty_iff_eq_empty.mp h, card_empty]
  exact Nat.zero_le _

theorem shortPool_card (k j : ℕ) (U : Mask) :
    (shortPool k j U).card ≤ j+(U.card-k)+64*threshold k+1+cutoff k := by
  refine (card_union_le ..).trans (Nat.add_le_add (front_card ..) ?_)
  rw [Nat.card_Icc]
  omega

theorem single_bounds (h : A ∈ singles B) : A ⊆ B ∧ B.card ≤ A.card + 1 := by
  rcases mem_insert.mp h with rfl|e
  · exact ⟨Subset.rfl,Nat.le_succ _⟩
  obtain ⟨d,hd,rfl⟩ := mem_image.mp e
  exact ⟨erase_subset ..,(card_erase_add_one hd).symm.le⟩

private theorem prefix_bounds (h : B ∈ prefixes H) :
    B ⊆ H ∧ ∀ d ∈ B, H.filter (· ≤ d) ⊆ B := by
  rcases mem_insert.mp h with rfl|e
  · exact ⟨empty_subset _,fun _ hd => (notMem_empty _ hd).elim⟩
  obtain ⟨u,_,rfl⟩ := mem_image.mp e
  refine ⟨filter_subset _ _,fun d hd v hv => ?_⟩
  obtain ⟨hv,le⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv,le.trans (mem_filter.mp hd).2⟩

theorem short_prefix (hj : A.card = j) (ha : A ∈ singles B) (hb : B ∈ prefixes H)
    (hu : H ⊆ U) (t : k ≤ H.card + 64*threshold k) : A ⊆ shortPool k j U := by
  obtain ⟨ab,cb⟩ := single_bounds ha
  obtain ⟨bh,hf⟩ := prefix_bounds hb
  intro d hd
  refine mem_union_left _ (mem_filter.mpr ⟨hu (bh (ab hd)),?_⟩)
  have cut : U.filter (· ≤ d) ⊆ (U \ H) ∪ B := by
    intro v hv
    obtain ⟨hv,le⟩ := mem_filter.mp hv
    by_cases h : v ∈ H
    · exact mem_union_right _ (hf d (ab hd) (mem_filter.mpr ⟨h,le⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩)
  refine (card_le_card cut).trans ((card_union_le ..).trans ?_)
  rw [card_sdiff_of_subset hu]
  omega

theorem included (h : A ∈ outline k D) : A ⊆ D := by
  obtain ⟨B,ha,hb⟩ := mem_outline.mp h
  refine (single_bounds ha).1.trans ?_
  rcases hb with p|⟨i,_,p|p|⟨C,c,_,rfl⟩⟩
  · exact (prefix_bounds p).1
  · exact (prefix_bounds p).1.trans sdiff_subset
  · exact p.trans (filter_subset _ _)
  exact union_subset sdiff_subset (c.trans (filter_subset _ _))

end
end Erdos1189.Fixed.Fk
