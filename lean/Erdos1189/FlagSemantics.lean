import Erdos1189.FlagProper
namespace Erdos1189.Flags
open Finset Matrix Erdos1189.Register Erdos1189.Rotation
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A B : Finset ℕ} {a z : ℕ → ℕ}
    {M : Machine K ℕ}

/-! Each tested functional sees a generator iff it sees the space.
No sum of the values of the generators is used. -/

theorem elsewhere (M : Machine K ℕ) (e : i ∉ u) (S : Finset ℕ) :
    flow M (insert i S) u = flow M S u := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    simp only [List.mem_cons,not_or] at e
    simp [flow,ih e.2,Ne.symm e.1]

theorem test (M : Machine K ℕ) (d : u.Nodup) (v : Orbit.legal u) (s : S ⊆ u.toFinset)
    (g : Test M) :
    (seen g (flow M S u).1 ↔ possible g u S) ∧ (seen g (flow M S u).2 ↔ lost g u S) := by
  induction u generalizing S g with
  | nil =>
    have : S = ∅ := by simpa using s
    subst S
    rw [flow,on_first]
    simp [possible,lost,fires,Register.read,initial,seen]
  | cons i u ih =>
    obtain ⟨e,d⟩ := List.nodup_cons.mp d
    have l := Orbit.size v List.mem_cons_self
    have h : Orbit.legal u := fun j m => v j (by simp [List.mem_toFinset.mp m])
    rw [List.toFinset_cons] at s
    by_cases q : i ∈ S
    · have r := smaller_erase s
      have b : i ∉ S.erase i := by simp
      have t := ih d h r
      rw [←insert_erase q,flow,ite_eq_left (mem_insert_self ..),elsewhere M e,
        possible_next g e l b,lost_next g e l b]
      simp only [allow,on_all,on_either,on_send,fun a => (t a).1,fun a => (t a).2,
        iff_self,and_self]
    have r : S ⊆ u.toFinset := by simpa [erase_eq_of_notMem q] using smaller_erase s
    obtain ⟨y,z⟩ := absent_both g u q
    rw [flow,ite_eq_right q,y,z]
    simp only [skip,on_send]
    exact ih d h r _

def finish (M : Machine K ℕ) (P : State M) :=
  seen (Pivot.probe M.first) P.1 ∧ ¬seen (Pivot.probe M.first) P.2

theorem minimal (M : Machine K ℕ) (d : u.Nodup) (v : Orbit.legal u) (s : S ⊆ u.toFinset) :
    finish M (flow M S u) ↔ fires (Pivot.probe M.first) u S ∧ ¬ lost (Pivot.probe M.first) u S := by
  obtain ⟨a,b⟩ := test M d v s (Pivot.probe M.first)
  rw [finish,a,b]
  constructor
  · rintro ⟨⟨B,h,t⟩,e⟩
    rcases eq_or_ssubset_of_subset h with rfl|q
    · exact ⟨t,e⟩
    exact (e ⟨B,q,t⟩).elim
  exact fun h => ⟨⟨S,Subset.rfl,h.1⟩,h.2⟩

end
end Erdos1189.Flags
