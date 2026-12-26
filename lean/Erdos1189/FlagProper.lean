import Erdos1189.FlagFires
namespace Erdos1189.Flags
open Finset Matrix Erdos1189.Register Erdos1189.Rotation
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A B : Finset ℕ} {a z : ℕ → ℕ}
    {M : Machine K ℕ}

/-! Missing the newly allowed site is already a proper omission.
Forgetting a site never freezes a choice on any retained site. -/

theorem smaller_erase (b : B ⊆ insert i S) : B.erase i ⊆ S := by
  intro j m
  exact (mem_insert.mp (b (mem_of_mem_erase m))).resolve_left (mem_erase.mp m).1

theorem absent_both (g : Test M) (u : List ℕ) (b : i ∉ S) :
    (possible g (i::u) S ↔ possible (prior g i 0) u S) ∧
    (lost g (i::u) S ↔ lost (prior g i 0) u S) := by
  refine ⟨?_,?_⟩
  · exact exists_congr fun B => and_congr_right fun t => absent _ (fun h => b (t h))
  exact exists_congr fun B => and_congr_right fun t => absent _ (fun h => b (t.1 h))

theorem possible_next (g : Test M) (e : i ∉ u) (l : 0 < i) (f : i ∉ S) :
    possible g (i::u) (insert i S) ↔ ∃ j ∈ alphabet i, possible (prior g i j) u S := by
  constructor
  · rintro ⟨B,h,t⟩
    obtain ⟨j,r,w⟩ := restore g e l t
    exact ⟨j,r,B.erase i,smaller_erase h,w⟩
  rintro ⟨j,m,B,h,t⟩
  cases j with
  | zero => exact ⟨B,h.trans (subset_insert ..),(absent g (fun q => f (h q))).mpr t⟩
  | succ j =>
    exact ⟨_,insert_subset_insert i h,present g e j (Nat.lt_of_succ_lt_succ (mem_range.mp m)) t⟩

theorem lost_next (g : Test M) (e : i ∉ u) (l : 0 < i) (f : i ∉ S) :
    lost g (i::u) (insert i S) ↔ (∃ j ∈ alphabet i, lost (prior g i j) u S) ∨
      possible (prior g i 0) u S := by
  have omitted (B : Finset ℕ) (h : B ⊆ S) (t : fires (prior g i 0) u B) :
      lost g (i::u) (insert i S) := by
    have q : i ∉ B := fun m => f (h m)
    exact ⟨B,⟨h.trans (subset_insert ..),fun z => q (z (mem_insert_self ..))⟩,(absent g q).mpr t⟩
  constructor
  · rintro ⟨B,h,t⟩
    have r := smaller_erase h.1
    by_cases q : i ∈ B
    · obtain ⟨j,m,w⟩ := restore g e l t
      have c : B.erase i ⊂ S :=
        ⟨r,fun z => h.2 (insert_subset_iff.mpr ⟨q,z.trans (erase_subset ..)⟩)⟩
      exact .inl ⟨j,m,_,c,w⟩
    exact .inr ⟨B,by rwa [erase_eq_of_notMem q] at r,(absent g q).mp t⟩
  rintro (⟨j,m,B,h,t⟩|⟨B,h,t⟩)
  · cases j with
    | zero => exact omitted B h.1 t
    | succ j =>
      refine ⟨_,⟨insert_subset_insert i h.1,fun z => h.2 ?_⟩,
        present g e j (Nat.lt_of_succ_lt_succ (mem_range.mp m)) t⟩
      intro q a
      exact (mem_insert.mp (z (mem_insert_of_mem a))).resolve_left (fun w => f (w ▸ a))
  exact omitted B h t

end
end Erdos1189.Flags
