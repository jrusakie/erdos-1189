import Erdos1189.OrbitMeasure
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Parameter-only answer. No arithmetic oracle for the ceiling.
A single program gives an optimizer and the shorter obstructions. -/

open Transport.Direct

def growTo (k : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | n+1,x => if box k x = 0 then growTo k n (2*x) else x

def heightBound (k : ℕ) := growTo k k (k+1)

def best (k : ℕ) :=
  let u := sites k (heightBound k)
  Indicator.pick u k (program u)

def rule (k : ℕ) :=
  if 5 ≤ k then some (height (best k)) else none

theorem catches (h : ∃ i ∈ largestModulus k, i ≤ 2^n*x) :
    0 < box k (growTo k n x) := by
  induction n generalizing x with
  | zero =>
    rw [growTo,present]
    simpa using h
  | succ n ih =>
    rw [growTo]
    split
    · exact ih (by rwa [←mul_assoc,←pow_succ])
    next t =>
      have q : 0 ≤ box k x := by rw [volume]; positivity
      exact q.lt_of_ne (Ne.symm t)

theorem enough (h : 5 ≤ k) : 0 < box k (heightBound k) := by
  apply catches
  refine ⟨_,(sharp_maximum k h).1,?_⟩
  rw [mul_comm (2^k)]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 3))

theorem threshold : IsLeast (largestModulus k) x ↔ 0 < box k x ∧ box k (x-1) = 0 := by
  rw [present,zero]
  constructor
  · intro j
    have := size_lower j.1
    exact ⟨⟨_,j.1,le_rfl⟩,fun i h => by have := j.2 h; omega⟩
  rintro ⟨⟨i,y,z⟩,g⟩
  have : i = x := by have := g i y; omega
  exact ⟨this ▸ y,fun j h => by have := g j h; omega⟩

theorem choose (d : u.Nodup) (v : legal u) (k : ℕ)
    (y : 0 < subtotal u (program u) k u.toFinset) :
    let A := Indicator.pick u k (program u)
    A ⊆ u.toFinset ∧ IsIrreducibleCoveringSet A ∧ A.card = k ∧
      ∀ B ⊆ u.toFinset, IsIrreducibleCoveringSet B → B.card = k → height A ≤ height B := by
  obtain ⟨_,⟨a,b,c⟩,g⟩ := Row.greedy (positive d v k) y _
    (fun _ m => (mem_sort _).mpr m) (pairwise_sort _ (· ≥ ·))
  exact ⟨a,b,c,fun _ s i p => g.least ⟨s,s,i,p⟩⟩

theorem optimal (h : 5 ≤ k) :
    IsIrreducibleCoveringSet (best k) ∧ (best k).card = k ∧
    IsLeast (largestModulus k) (height (best k)) := by
  obtain ⟨d,v,c⟩ := site_ok k (heightBound k)
  have f : (sites k (heightBound k)).toFinset = Profile.core k (heightBound k) :=
    sort_toFinset _ _
  have g : 0 < subtotal (sites k (heightBound k)) (program (sites k (heightBound k))) k
      (sites k (heightBound k)).toFinset := by rw [f]; exact enough h
  obtain ⟨s,i,t,w⟩ := choose d v k g
  refine ⟨i,t,⟨_,i,t,Transport.Direct.at_height i.1.nonempty⟩,?_⟩
  rintro x ⟨S,j,e,y⟩
  by_cases a : heightBound k ≤ x
  · refine (height_le ?_).trans a
    intro m b
    have z := Profile.contained k (heightBound k) (f ▸ s b)
    exact (mem_Icc.mp (mem_filter.mp z).1).2
  have z := Profile.kept j e.le (fun _ q => (y.2 q).trans (le_of_not_ge a))
  exact (w S (z.trans c) j e).trans (height_le fun _ q => y.2 q)

theorem attained (h : 5 ≤ k) :
    IsCoveringSet (best k) ∧ (best k).card = k ∧
    (∀ i ∈ best k, ¬IsCoveringSet ((best k).erase i)) ∧
    (∀ B, IsIrreducibleCoveringSet B → B.card = k → height (best k) ≤ height B) := by
  obtain ⟨i,t,l⟩ := optimal h
  exact ⟨i.1,t,(irreducible_iff_deletions.mp i).2,
    fun B b g => l.2 ⟨B,b,g,Transport.Direct.at_height b.1.nonempty⟩⟩

theorem returns (h : 5 ≤ k) : rule k = some (erdos_1189.parts.ii.answer k).1 := by
  rw [rule,ite_eq_left h]
  exact congrArg some ((optimal h).2.2.unique
    (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1)

end
end Erdos1189.Orbit
