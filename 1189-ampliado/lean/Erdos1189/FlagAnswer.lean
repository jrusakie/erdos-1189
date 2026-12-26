import Erdos1189.FlagBox
namespace Erdos1189.Flags
open Finset Matrix Erdos1189.Register Erdos1189.Rotation
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A B : Finset ℕ} {a z : ℕ → ℕ}
    {M : Machine K ℕ}

open Erdos1189.Transport Erdos1189.Indicator

/-! No successive removal of mark alphabets, extra program on the
masks, or candidate oracle is used to find the pointwise minimum. -/

def heightPrice (S : Finset ℕ) := (Direct.height S : ℚ)

theorem smaller_impossible (e : solveBox K k x heightPrice = some S) :
    IsIrreducibleCoveringSet S ∧ S.card = k ∧ IsLeast (largestModulus k) (Direct.height S) := by
  obtain ⟨h,t⟩ := optimal_final heights e
  obtain ⟨i,c,b⟩ := RankGap.mem_boxSet.mp h
  refine ⟨i,c,⟨_,i,c,Direct.at_height i.1.nonempty⟩,?_⟩
  rintro y ⟨T,w,g,j⟩
  by_cases a : x ≤ y
  · exact (Direct.height_le b).trans a
  have v := t T (RankGap.mem_boxSet.mpr ⟨w,g,fun _ m => (j.2 m).trans (le_of_not_ge a)⟩)
  exact (Nat.cast_le.mp v).trans (Direct.height_le fun _ m => j.2 m)

theorem richest (e : solveBox K k x (fun A => -rationalMass A) = some S) :
    S ∈ RankGap.boxSet k x ∧ ∀ T ∈ RankGap.boxSet k x, rationalMass T ≤ rationalMass S := by
  obtain ⟨h,t⟩ := optimal_final sums e
  exact ⟨h,fun T m => neg_le_neg_iff.mp (t T m)⟩


def increase (k : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | n+1,x => if solveBox Binary k x heightPrice = none then increase k n (2*x) else x

def horizon (k : ℕ) := increase k k (k+1)

def winner (k : ℕ) := (solveBox Binary k (horizon k) heightPrice).getD ∅

def rule (k : ℕ) : Option ℕ :=
  if 5 ≤ k then some (Direct.height (winner k)) else none

theorem reached (h : ∃ i ∈ largestModulus k, i ≤ 2^n*x) :
    solveBox Binary k (increase k n x) heightPrice ≠ none := by
  induction n generalizing x with
  | zero =>
    rw [increase,ne_eq,negative_box Binary (show tracks tall heightPrice from heights)]
    obtain ⟨i,t,q⟩ := h
    exact fun m => (not_lt_of_ge (by simpa using q)) (m _ t)
  | succ n ih =>
    rw [increase]
    split
    · exact ih (by rwa [←mul_assoc,←pow_succ])
    next j => exact j

theorem found (h : 5 ≤ k) :
    solveBox Binary k (horizon k) heightPrice = some (winner k) := by
  have t : solveBox Binary k (horizon k) heightPrice ≠ none := by
    apply reached
    refine ⟨_,(sharp_maximum k h).1,?_⟩
    rw [mul_comm (2^k)]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 3))
  rw [winner]
  cases e : solveBox Binary k (horizon k) heightPrice
  · exact (t e).elim
  rfl

theorem optimal (h : 5 ≤ k) :
    IsIrreducibleCoveringSet (winner k) ∧ (winner k).card = k ∧
      IsLeast (largestModulus k) (Direct.height (winner k)) := smaller_impossible (found h)

theorem returns (h : 5 ≤ k) : rule k = some (erdos_1189.parts.ii.answer k).1 := by
  rw [rule,ite_eq_left h]
  exact congrArg some ((optimal h).2.2.unique
    (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1)

theorem answer (h : 5 ≤ k) :
    Orbit.realizes (winner k) (marks k (horizon k) (winner k)) ∧
    (∀ i ∈ winner k, marks k (horizon k) (winner k) i < i) ∧ (winner k).card = k ∧
    (∀ i ∈ winner k, ∀ b : ℕ → ℤ, ∃ z : ℤ, ∀ m ∈ (winner k).erase i,
      ¬ z ≡ b m [ZMOD m]) ∧
    IsLeast (largestModulus k) (Direct.height (winner k)) ∧
    rule k = some (erdos_1189.parts.ii.answer k).1 ∧
    IsGreatest (largestModulus k) (3 * 2^(k-3)) := by
  obtain ⟨i,t,l⟩ := optimal h
  obtain ⟨m,r⟩ := recovered (optimal_final heights (found h)).1
  refine ⟨m,r,t,?_,l,returns h,sharp_maximum k h⟩
  intro j q b
  by_contra! p
  exact (irreducible_iff_deletions.mp i).2 j q ⟨fun _ z => i.1.1 _ (mem_erase.mp z).2,b,p⟩

end
end Erdos1189.Flags
