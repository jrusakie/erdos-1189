import Erdos1189.FmGenerate

/-! No dead prefixes. The center letter itself is a mark at every
positive label, and consumes zero from any remaining budget. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

variable {k d : ℕ} {S D : Mask} {c : Piece → ℕ} {a : Grid.Choice}

namespace Fm

theorem center_mark (pos : ∀ x ∈ D, 0 < x) (hc : c ∈ centerKeys k D) (hd : d ∈ D) :
    c (tag k d) < d ∧ c (tag k d) % (tag k d).1 = c (tag k d) := by
  have hi : tag k d ∈ pieces k D := mem_image_of_mem _ hd
  have lt := mem_range.mp (cube_on hc _ hi)
  have dvd := pieces_dvd (show d ∈ block k D (tag k d) from mem_filter.mpr ⟨hd,rfl⟩)
  exact ⟨lt.trans_le (Nat.le_of_dvd (pos d hd) dvd),Nat.mod_eq_of_lt lt⟩

theorem generate_nonempty (pos : ∀ x ∈ D, 0 < x) (hc : c ∈ centerKeys k D)
    {ds : List ℕ} (sub : ∀ x ∈ ds, x ∈ D) (b : Piece → ℕ) :
    (generate k c ds b).Nonempty := by
  induction ds generalizing b with
  | nil => exact singleton_nonempty _
  | cons d ds ih =>
    obtain ⟨lt,eq⟩ := center_mark pos hc (sub d List.mem_cons_self)
    have ok : c (tag k d) ∈ available k c b d :=
      mem_filter.mpr ⟨mem_range.mpr lt,by simp [cost,eq]⟩
    obtain ⟨f,h⟩ := ih (fun x hx => sub x (List.mem_cons_of_mem _ hx))
      (rest k c b d (c (tag k d)))
    exact ⟨_,mem_biUnion.mpr ⟨_,ok,mem_image.mpr ⟨f,h,rfl⟩⟩⟩

end Fm

/-- This holds for every sublist, hence for every prefix of the sorted list. -/
theorem valMarks_extend (pos : ∀ x ∈ D, 0 < x) (hc : c ∈ centerKeys k D)
    (sub : S ⊆ D) (ha : a ∈ valMarks k S c) :
    ∃ f ∈ valMarks k D c, (∀ d ∈ S, f d = a d) ∧ ∀ d ∈ D \ S, f d = c (tag k d) := by
  obtain ⟨r,t⟩ := (mem_valMarks.mp ha).1
  let f (d : ℕ) := if d ∈ S then a d else c (tag k d)
  have v : Fm.Valid k D c (fun _ => 2 * (threshold k - 1)) f := by
    constructor
    · intro d hd
      by_cases h : d ∈ S
      · simpa only [f,ite_eq_left h] using r d h
      simpa only [f,ite_eq_right h] using (Fm.center_mark pos hc hd).1
    intro i
    refine le_trans ?_ (t i)
    apply card_le_card
    intro d m
    obtain ⟨p,ne⟩ := mem_filter.mp m
    obtain ⟨hd,eq⟩ := mem_filter.mp p
    have h : d ∈ S := by
      by_contra out
      rw [← eq] at ne
      exact ne (by simpa only [f,ite_eq_right out] using (Fm.center_mark pos hc hd).2)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,eq⟩,by simpa only [f,ite_eq_left h] using ne⟩
  refine ⟨narrow D f, mem_valMarks.mpr ⟨v.transfer (fun _ h => narrow_on f h),
    fun _ e => Fm.narrow_zero f e⟩,fun d h => ?_,fun d h => ?_⟩
  · rw [narrow_on f (sub h)]
    exact ite_eq_left h
  obtain ⟨hd,out⟩ := mem_sdiff.mp h
  rw [narrow_on f hd]
  exact ite_eq_right out

end
end Erdos1189.Fixed
