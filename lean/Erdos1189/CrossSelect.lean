import Erdos1189.CrossIncidence
namespace Erdos1189.Cross
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
variable {A₀ B F V W : Raw R} {φ : R →+* K} {z : R}

/-! Locate a nonzero entry of a linear combination of rows. The
homogeneous test has no divisibility restriction and excludes exponent zero. -/

def letters (r : ℕ) (_ : ℕ) := (List.range (r+1)).filter (fun n => decide (n ≠ 0))

theorem domain :
    b ∈ Search.spells (letters r) (S.sort (· ≤ ·)) ↔ along S r b := by
  simp only [Search.spells,Tape.opts_iff (sort_nodup _ _),letters,sort_toFinset,mem_sort,
    List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨Subset.antisymm s (fun i m => Finsupp.mem_support_iff.mpr (h i m).2),fun i => ?_⟩
    by_cases q : i ∈ S
    · exact (h i q).1
    rw [Finsupp.notMem_support_iff.mp (fun m => q (s m))]
    exact Nat.zero_le _
  exact fun h => ⟨h.1.subset,fun i m => ⟨h.2 i,Finsupp.mem_support_iff.mp (by rwa [h.1])⟩⟩

theorem error (x : confined (atSupport S k r) B) (v : S ≠ ∅) :
    Search.errorAt ∅ 1 S.card r (weight (mirror S B)) (letters r) (S.sort (· ≤ ·)) b ↔
      along S r b ∧ byRow r b B ≠ 0 := by
  rw [Search.errorAt,domain,and_congr_right_iff]
  intro l
  have t : b ≠ 0 := fun z => v (by rw [←l.1,z,Finsupp.support_zero])
  rw [reflection x l,charge]
  simp [Search.eligible,l.1,unblocked,target,t]

variable [DecidableEq R]

def locateColumn (S : Mask) (r : ℕ) (B : Raw R) :=
  if S = ∅ then
    if byRow r 0 B = 0 then none else some 0
  else
    let A := mirror S B
    Search.select ∅ 1 S.card r (Adaptive.active A) (weight A) (letters r) (S.sort (· ≤ ·))

theorem detects (x : confined (atSupport S k r) B) :
    match locateColumn S r B with
    | none => ∀ b, along S r b → byRow r b B = 0
    | some b => along S r b ∧ byRow r b B ≠ 0 := by
  rw [locateColumn]
  by_cases z : S = ∅
  · rw [ite_eq_left z]
    by_cases a : byRow r 0 B = 0
    · rw [ite_eq_left a]
      intro b h
      rwa [Finsupp.support_eq_empty.mp (h.1.trans z)]
    rw [ite_eq_right a]
    exact ⟨by simp [along,z],a⟩
  rw [ite_eq_right z]
  dsimp only
  cases t : Search.select ∅ 1 S.card r (Adaptive.active (mirror S B)) (weight (mirror S B))
      (letters r) (S.sort (· ≤ ·)) with
  | none =>
    intro b h
    exact Classical.byContradiction fun p =>
      Search.stop (sort_nodup _ _) (Adaptive.finite _) t _ ((error x z).mpr ⟨h,p⟩)
  | some b => exact (error x z).mp (Search.least (sort_nodup _ _) (Adaptive.finite _) t).1

end Erdos1189.Cross
