import Erdos1189.FlagSemantics
namespace Erdos1189.Flags
open Finset Matrix Erdos1189.Register Erdos1189.Rotation
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A B : Finset ℕ} {a z : ℕ → ℕ}
    {M : Machine K ℕ}

/-! Covering interpretation of the flags. Only the universal test of
a fixed marking is used. It is enough to get scores right to degree k. -/

variable {F : Machine K ℕ → Machine K ℕ}

theorem win (f : faithful u k F) (v : Orbit.legal u) (s : S ⊆ u.toFinset)
    (b : S.card ≤ k) :
    fires (M:=placement F u) (Pivot.probe (placement F u).first) u S ↔ IsCoveringSet S := by
  change (∃ a : ℕ → ℕ, evalAt (placement F u) u S a ≠ 0) ↔ _
  simp only [places f v s b,nonzero_bit]
  constructor
  · rintro ⟨a,h⟩
    exact Orbit.to_integers v s h
  intro t
  obtain ⟨a,_,h⟩ := Orbit.from_integers v s t
  exact ⟨a,h⟩

theorem irreducible (f : faithful u k F) (d : u.Nodup) (v : Orbit.legal u)
    (s : S ⊆ u.toFinset) (b : S.card ≤ k) :
    finish (placement F u) (flow (placement F u) S u) ↔ IsIrreducibleCoveringSet S := by
  rw [minimal _ d v s,win f v s b]
  constructor
  · rintro ⟨t,z⟩
    exact ⟨t,fun B h e => z ⟨B,h,(win f v (h.1.trans s) ((card_le_card h.1).trans b)).mpr e⟩⟩
  rintro ⟨t,z⟩
  refine ⟨t,?_⟩
  rintro ⟨B,h,e⟩
  exact z B h ((win f v (h.1.trans s) ((card_le_card h.1).trans b)).mp e)

theorem skip_dead (i : ℕ) {P : State M} (h : P.1 = P.2) : (skip M i P).1 = (skip M i P).2 :=
  congrArg (send M i 0) h

theorem allow_dead (i : ℕ) {P : State M} (h : P.1 = P.2) :
    (allow M i P).1 = (allow M i P).2 := by
  have t : send M i 0 P.2 ≤ sendAll M i P.2 :=
    le_iSup_of_le (⟨0,by simp [alphabet]⟩ : ↥(alphabet i)) le_rfl
  simp only [allow,h,sup_eq_left.mpr t]

theorem active (h : finish M (flow M S u)) : (flow M S u).1 ≠ (flow M S u).2 := by
  intro e
  exact h.2 (e ▸ h.1)

end
end Erdos1189.Flags
