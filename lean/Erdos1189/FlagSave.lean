import Erdos1189.FlagTable
namespace Erdos1189.Flags
open Finset Matrix Erdos1189.Register Erdos1189.Rotation
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A B : Finset ℕ} {a z : ℕ → ℕ}
    {M : Machine K ℕ}

variable {rate : ℕ → ℚ → ℚ} {cost : Finset ℕ → ℚ}

/-! Induction preserves an optimum for every productive joint state.
The representative may have entirely different labels and marks. -/

theorem represent (t : tracks rate cost) (d : u.Nodup) (s : S ⊆ u.toFinset)
    (b : S.card ≤ k) (p : productive M u S) :
    ∃ T ∈ table M k cost u, tag M u T = tag M u S ∧ cost T ≤ cost S := by
  induction u generalizing S with
  | nil =>
    have : S = ∅ := by simpa using s
    exact ⟨S,by simp [table,this],rfl,le_rfl⟩
  | cons i u ih =>
    obtain ⟨e,d⟩ := List.nodup_cons.mp d
    rw [List.toFinset_cons] at s
    have r := smaller_erase s
    have q : i ∉ S.erase i := by simp
    have a (T : Finset ℕ) (l : T ∈ table M k cost u) : i ∉ T :=
      fun w => e (List.mem_toFinset.mp ((legal_keys l).1 w))
    by_cases h : i ∈ S
    · have h' : productive M u (S.erase i) := by
        intro z
        apply p
        rw [←insert_erase h,flow,ite_eq_left (mem_insert_self ..),elsewhere M e]
        exact allow_dead i z
      obtain ⟨T,m,z,g⟩ := ih d r ((card_le_card (erase_subset ..)).trans b) h'
      obtain ⟨c,f⟩ := tag_parts z
      apply save_step b p (mem_union_right _ (mem_image_of_mem (insert i) m))
      · rw [←insert_erase h,step_on M e q,step_on M e (a T m),c,f]
      rw [←insert_erase h,t.add i T (a T m),t.add i _ q]
      exact t.mono i g
    rw [erase_eq_of_notMem h] at r
    have h' : productive M u S := by
      intro z
      apply p
      rw [flow,ite_eq_right h]
      exact skip_dead i z
    obtain ⟨T,m,z,g⟩ := ih d r b h'
    obtain ⟨c,f⟩ := tag_parts z
    refine save_step b p (mem_union_left _ m) ?_ g
    rw [step_off M h,step_off M (a T m),c,f]

end
end Erdos1189.Flags
