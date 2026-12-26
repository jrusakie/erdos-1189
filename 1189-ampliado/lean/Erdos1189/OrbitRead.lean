import Erdos1189.OrbitForget
import Erdos1189.SignalChoose
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Only the exponent-zero test at evaluation time is special. A
full contraction also works and avoids a support convention. -/

def finish (X : Device) : Readout :=
  Register.fold X (fun i _ => digit i) (fun _ s t => (s,t))

def permit (u : List ℕ) := finish (forget (completeLine u) u)

def refuse (M : Readout) (i : ℕ) :=
  plus (fixed 1) (minus (times (Indicator.ask i) (omitAt M i)))

def every (M : Readout) : List ℕ → Readout
  | [] => fixed 1
  | i::w => times (refuse M i) (every M w)

def program (u : List ℕ) := times (permit u) (every (permit u) u)

theorem finish_score (d : u.Nodup) (ξ : ℂ) (X : Device) (S : Mask) :
    ((score (finish X) u (bits S) : ℚ) : ℂ) = view u ξ X S (fun _ => 0) := by
  rw [finish,fold_score _ _ _ _ d,view,Rat.cast_sum]
  have h (e : Index) : amp u.toFinset ξ (fun _ => 0) e = 1 := by simp [amp]
  simp only [h,mul_one]
  rfl

theorem permit_value (d : u.Nodup) (v : legal u) (s : S ⊆ u.toFinset) :
    score (permit u) u (bits S) = bit S := by
  let ξ := Complex.exp (2 * Real.pi * Complex.I / period u.toFinset)
  have η : IsPrimitiveRoot ξ (period u.toFinset) := Complex.isPrimitiveRoot_exp _ (period_ne v)
  apply Rat.cast_injective (α:=ℂ)
  rw [permit,finish_score d ξ,allowed η d v s]
  by_cases t : IsCoveringSet S <;> simp [flag,bit,t]

theorem refuse_value (d : u.Nodup) (v : legal u)
    (s : S ⊆ u.toFinset) (m : i ∈ u.toFinset) :
    score (refuse (permit u) i) u (bits S) =
      if i ∈ S → ¬IsCoveringSet (S.erase i) then 1 else 0 := by
  rw [refuse,plus_score,fixed_score d,minus_score,times_score,ask_score m,omit_score,
    permit_value d v ((erase_subset i S).trans s)]
  by_cases t : i ∈ S <;> by_cases q : IsCoveringSet (S.erase i) <;> simp [t,q,bit]

theorem every_value (d : u.Nodup) (v : legal u)
    (s : S ⊆ u.toFinset) (f : w.toFinset ⊆ u.toFinset) :
    score (every (permit u) w) u (bits S) =
    if ∀ i ∈ w, i ∈ S → ¬IsCoveringSet (S.erase i) then 1 else 0 := by
  induction w with
  | nil => simp [every,fixed_score d]
  | cons i w ih =>
    rw [List.toFinset_cons,insert_subset_iff] at f
    rw [every,times_score,refuse_value d v s f.1,ih f.2]
    simp only [List.forall_mem_cons]
    split <;> split <;> simp_all

theorem reads (d : u.Nodup) (v : legal u) (s : S ⊆ u.toFinset) :
    score (program u) u (bits S) = if IsIrreducibleCoveringSet S then 1 else 0 := by
  have q : (∀ i ∈ u, i ∈ S → ¬IsCoveringSet (S.erase i)) ↔
      (∀ i ∈ S, ¬IsCoveringSet (S.erase i)) :=
    ⟨fun h i b => h i (List.mem_toFinset.mp (s b)) b,fun h i _ => h i⟩
  rw [program,times_score,permit_value d v s,every_value d v s Subset.rfl]
  simp only [bit,irreducible_iff_deletions,q]
  split <;> split <;> simp_all

end
end Erdos1189.Orbit
