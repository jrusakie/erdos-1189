import Erdos1189.GlobalShift
namespace Erdos1189.Global
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive Erdos1189.Cross
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
variable {A₀ B F V W : Raw R} {φ : R →+* K} {z : R}
variable [DecidableEq R] {G : Frame R} {J : Finset Index}

/-! Locate a column across the whole box, including all sub-supports. -/

def select (U : Mask) (r : ℕ) (B : Raw R) :=
  if U = ∅ then
    if byRow r 0 B = 0 then none else some 0
  else
    (Search.select ∅ 1 U.card (r+1) (Adaptive.active B) (weight B)
      (Cross.letters (r+1)) (U.sort (· ≤ ·))).map (lower U)

omit [DecidableEq R] in
theorem mismatch (a : confined (openRow U k r P) B) (v : U ≠ ∅) :
    Search.errorAt ∅ 1 U.card (r+1) (weight B) (Cross.letters (r+1)) (U.sort (· ≤ ·)) c ↔
      along U (r+1) c ∧ byRow r (lower U c) B ≠ 0 := by
  rw [Search.errorAt,Cross.domain,and_congr_right_iff]
  intro l
  have t : c ≠ 0 := fun z => v (by rw [←l.1,z,Finsupp.support_zero])
  rw [←reflected a l,Cross.charge]
  simp [Search.eligible,l.1,unblocked,target,t]

theorem column (a : confined (openRow U k r P) B) :
    match select U r B with
    | none => ∀ b, boxColumn U r b → byRow r b B = 0
    | some b => boxColumn U r b ∧ byRow r b B ≠ 0 := by
  rw [select]
  by_cases z : U = ∅
  · rw [ite_eq_left z]
    by_cases q : byRow r 0 B = 0
    · rw [ite_eq_left q]
      intro b h
      rwa [Finsupp.support_eq_empty.mp (Subset.antisymm (h.1.trans z.subset) (empty_subset _))]
    rw [ite_eq_right q]
    exact ⟨by simp [boxColumn],q⟩
  rw [ite_eq_right z]
  cases t : Search.select ∅ 1 U.card (r+1) (Adaptive.active B) (weight B)
      (Cross.letters (r+1)) (U.sort (· ≤ ·)) with
  | none =>
    intro b h
    obtain ⟨c,l,rfl⟩ := up h
    exact Classical.byContradiction fun p =>
      Search.stop (sort_nodup _ _) (Adaptive.finite _) t _ ((mismatch a z).mpr ⟨l,p⟩)
  | some c =>
    obtain ⟨l,p⟩ := (mismatch a z).mp (Search.least (sort_nodup _ _) (Adaptive.finite _) t).1
    exact ⟨down l,p⟩

end Erdos1189.Global
