import Erdos1189.FbRanks
import Erdos1189.Rough

/-! Accounting for the pieces of any fixed sublist of the global interval. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical

theorem factor_ge {k d y : ℕ} (h : Grid.hasDiv (width k) y d) : y ≤ factor k d := by
  obtain ⟨t, ht, hd⟩ := h
  obtain ⟨hy, hw⟩ := mem_Icc.mp ht
  by_cases hz : 0 < t
  · exact hy.trans (le_sup (s := (Icc 1 (width k)).filter (· ∣ d)) (f := id)
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨hz,hw⟩,hd⟩))
  · omega

/-- For each divisor at most one global block is short. -/
theorem short_unique {k x : ℕ} {i j : Piece}
    (hi : i ∈ pieces k (Icc 1 x)) (hj : j ∈ pieces k (Icc 1 x))
    (ai : (block k (Icc 1 x) i).card ≠ 64 * threshold k)
    (aj : (block k (Icc 1 x) j).card ≠ 64 * threshold k)
    (h : i.1 = j.1) : i = j := by
  refine Prod.ext h ?_
  rcases lt_trichotomy i.2 j.2 with lt | eq | gt
  · exact False.elim (ai (full_before hj h lt))
  · exact eq
  · exact False.elim (aj (full_before hi h.symm gt))

theorem global_pieces_le (k x : ℕ) :
    (pieces k (Icc 1 x)).card ≤ x / (64 * threshold k) + width k := by
  let U := Icc 1 x
  let S := pieces k U
  let R := S.filter fun i => (block k U i).card ≠ 64 * threshold k
  have rs : R ⊆ S := filter_subset _ _
  have small : R.card ≤ width k := by
    have cap : (Icc 1 (width k)).card = width k := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    refine le_trans ?_ cap.le
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro i hi
      exact mem_Icc.mpr ⟨pieces_pos (rs hi), pieces_le (rs hi)⟩
    · intro i hi j hj h
      exact short_unique (rs hi) (rs hj) (mem_filter.mp hi).2 (mem_filter.mp hj).2 h
  have full (i) (hi : i ∈ S \ R) : (block k U i).card = 64 * threshold k := by
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
    exact of_not_not fun h => hn (mem_filter.mpr ⟨hs,h⟩)
  have large : (S \ R).card ≤ x / (64 * threshold k) := by
    apply (Nat.le_div_iff_mul_le (batch_pos k)).mpr
    calc
      _ = ∑ _ ∈ S \ R, 64 * threshold k := by rw [sum_const, smul_eq_mul]
      _ = ∑ i ∈ S \ R, (block k U i).card := (sum_congr rfl full).symm
      _ ≤ ∑ i ∈ S, (block k U i).card :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
      _ = x := by rw [show S = pieces k U from rfl, blocks_sum]
                  exact (Nat.card_Icc _ _).trans (Nat.add_sub_cancel _ _)
  exact (card_sdiff_add_card_eq_card rs).symm.le.trans (Nat.add_le_add large small)

theorem block_restrict {k : ℕ} {D E : Mask} {i : Piece} (h : D ⊆ E) :
    block k D i = D ∩ block k E i := by
  ext d
  simp only [block, mem_filter, mem_inter]
  exact ⟨fun z => ⟨z.1, h z.1, z.2⟩, fun z => ⟨z.1, z.2.2⟩⟩

theorem pieces_subset {k : ℕ} {D E : Mask} (h : D ⊆ E) :
    pieces k D ⊆ pieces k E := image_mono _ h

theorem pieces_card_le {k x : ℕ} {D : Mask} (hD : D ⊆ Icc 1 x) :
    (pieces k D).card ≤ x / (64 * threshold k) + width k :=
  (card_le_card (pieces_subset hD)).trans (global_pieces_le k x)

/-- A bound for the union of any collection of local exception sets. -/
theorem exception_bound {k x : ℕ} {D : Mask} (hD : D ⊆ Icc 1 x)
    {e : Piece → Mask}
    (he : ∀ i ∈ pieces k D, (e i).card ≤ 2 * (threshold k - 1)) :
    ((pieces k D).biUnion e).card ≤
      (x / (64 * threshold k) + width k) * (2 * (threshold k - 1)) := by
  refine card_biUnion_le.trans ((sum_le_sum he).trans ?_)
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (pieces_card_le hD)

theorem center_card_le {k x : ℕ} {D : Mask} {c : Piece → ℕ} {a : Grid.Choice}
    (hD : D ⊆ Icc 1 x) (h : center k D c a) :
    (D.filter fun d => a d % (tag k d).1 ≠ c (tag k d)).card ≤
      (x / (64 * threshold k) + width k) * (2 * (threshold k - 1)) := by
  let e (i : Piece) := (block k D i).filter fun d => a d % i.1 ≠ c i
  have he (i) (hi : i ∈ pieces k D) : (e i).card ≤ 2 * (threshold k - 1) :=
    (h i hi).2
  refine (card_le_card ?_).trans (exception_bound hD he)
  intro d hd
  obtain ⟨hd,hne⟩ := mem_filter.mp hd
  exact mem_biUnion.mpr ⟨tag k d, mem_image_of_mem _ hd,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hd,rfl⟩, hne⟩⟩

end Erdos1189.Fixed
