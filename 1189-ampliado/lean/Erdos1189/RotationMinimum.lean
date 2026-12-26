import Erdos1189.RotationSolve
namespace Erdos1189.Rotation
open Finset Erdos1189.Register Erdos1189.Grid
open Erdos1189.Orbit
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A : Finset ℕ} {a z g : ℕ → ℕ}
    {F : Machine K ℕ → Machine K ℕ} {M N : Machine K ℕ}
open Erdos1189.Transport Erdos1189.Transport.Direct
open Erdos1189.Indicator

/-! Parameter-only answer. A positive window proves both attainment
and the global lower bound. No height before it needs to be trusted. -/

theorem smaller_impossible (e : solve K k x tall = some S) :
    IsIrreducibleCoveringSet S ∧ S.card = k ∧ IsLeast (largestModulus k) (Direct.height S) := by
  obtain ⟨h,t⟩ := solved heights e
  obtain ⟨i,c,b⟩ := RankGap.mem_boxSet.mp h
  refine ⟨i,c,⟨_,i,c,Direct.at_height i.1.nonempty⟩,?_⟩
  rintro y ⟨T,w,g,j⟩
  by_cases a : x ≤ y
  · exact (Direct.height_le b).trans a
  have v := t T (RankGap.mem_boxSet.mpr ⟨w,g,fun _ m => (j.2 m).trans (le_of_not_ge a)⟩)
  exact (Nat.cast_le.mp v).trans (Direct.height_le fun _ m => j.2 m)

theorem richest (e : solve K k x rich = some S) :
    S ∈ RankGap.boxSet k x ∧ ∀ T ∈ RankGap.boxSet k x, rationalMass T ≤ rationalMass S := by
  obtain ⟨h,t⟩ := solved sums e
  exact ⟨h,fun T m => neg_le_neg_iff.mp (t T m)⟩

abbrev Binary := ZMod 2

def increase (k : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | n+1,x => if solve Binary k x tall = none then increase k n (2*x) else x

def horizon (k : ℕ) := increase k k (k+1)

def winner (k : ℕ) := (solve Binary k (horizon k) tall).getD ∅

def rule (k : ℕ) : Option ℕ :=
  if 5 ≤ k then some (Direct.height (winner k)) else none

theorem reached (h : ∃ i ∈ largestModulus k, i ≤ 2^n*x) :
    solve Binary k (increase k n x) tall ≠ none := by
  induction n generalizing x with
  | zero =>
    rw [increase,ne_eq,negative_iff Binary heights]
    obtain ⟨i,t,q⟩ := h
    exact fun m => (not_lt_of_ge (by simpa using q)) (m _ t)
  | succ n ih =>
    rw [increase]
    split
    · exact ih (by rwa [←mul_assoc,←pow_succ])
    next j => exact j

theorem found (h : 5 ≤ k) :
    solve Binary k (horizon k) tall = some (winner k) := by
  have t : solve Binary k (horizon k) tall ≠ none := by
    apply reached
    refine ⟨_,(sharp_maximum k h).1,?_⟩
    rw [mul_comm (2^k)]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 3))
  rw [winner]
  cases e : solve Binary k (horizon k) tall
  · exact (t e).elim
  rfl

theorem optimal (h : 5 ≤ k) :
    IsIrreducibleCoveringSet (winner k) ∧ (winner k).card = k ∧
      IsLeast (largestModulus k) (Direct.height (winner k)) := smaller_impossible (found h)

theorem returns (h : 5 ≤ k) : rule k = some (erdos_1189.parts.ii.answer k).1 := by
  rw [rule,ite_eq_left h]
  exact congrArg some ((optimal h).2.2.unique
    (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1)

end
end Erdos1189.Rotation
