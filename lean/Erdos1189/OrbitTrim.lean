import Erdos1189.CycleAnswer
/-! Full-period omission only asks about subsets of the original labels. -/
namespace Erdos1189.Phase
open Finset Erdos1189.Span
variable {K : Type} [Field K] {Z : Type} {ξ : K} {u v : List ℕ} {S T U : Finset ℕ}
    {L k m i j n r d z : ℕ} {b c : Index} {l : List Z} {x y w : Chain K Z}

open Grid

def available (L : ℕ) (U : Mask) (k : ℕ) :=
  L = 0 ∨ rejects L k k (U.sort (· ≤ ·)) = false

instance (L U k) : Decidable (available L U k) := by unfold available; infer_instance

theorem available_iff (v : ∀ i ∈ U, i ∣ L) :
    available L U k ↔ ∃ S ⊆ U, S.card ≤ k ∧ Possible (range L) S := by
  by_cases e : L = 0
  · subst L
    refine ⟨fun _ => ⟨∅,empty_subset _,by simp,fun _ => 0,?_,?_⟩,fun _ => .inl rfl⟩
    · simp [Regular]
    · simp [Solves]
  rw [available,or_iff_right e,←Bool.not_eq_true,full (Nat.pos_of_ne_zero e) v,not_not]

theorem available_eq {J : Finset Cut} (t : S ⊆ U) :
    available (period U) S k = Scalar.feasible (range (period U)) S k i J :=
  propext ((available_iff (fun _ m => divides_period (t m))).trans Scalar.feasible_iff.symm)

theorem trim_on {Q R : Mask → Prop} [DecidablePred Q] [DecidablePred R]
    (e : ∀ D ⊆ U, Q D = R D) (l : List ℕ) (s : S ⊆ U) :
    Scalar.trim Q l S = Scalar.trim R l S := by
  induction l generalizing S with
  | nil => rfl
  | cons d l ih =>
    have t := (erase_subset d S).trans s
    rw [Scalar.trim,Scalar.trim]
    split <;> rename_i z <;> rw [e _ t] at z
    · rw [ite_eq_left z,ih t]
    · rw [ite_eq_right z,ih s]

theorem one_on {Q R : Mask → Prop} [DecidablePred Q] [DecidablePred R]
    (e : ∀ D ⊆ U, Q D = R D) :
    Scalar.one Q U = Scalar.one R U := trim_on e _ Subset.rfl
end Erdos1189.Phase
