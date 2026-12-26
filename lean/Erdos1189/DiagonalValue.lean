import Erdos1189.ReadDiagonal
/-! An evaluator for all k by repeated enlargement of the box. -/
namespace Erdos1189.Row
open Finset Erdos1189.Span Erdos1189.Phase
variable {Z : Type} {L k m i j n r d : ℕ} {u v : List ℕ} {S T U D : Finset ℕ}
    {b c e : Index} {ξ : ℂ}

open Grid Transport Transport.Direct
variable {x a : ℕ} {f : ℕ → ℕ → Option Mask}

def widen (f : ℕ → ℕ → Option Mask) (k : ℕ) : ℕ → ℕ → Option Mask
  | 0,x => f k x
  | n+1,x =>
    match f k x with
    | none => widen f k n (2*x)
    | some A => some A

def via (f : ℕ → ℕ → Option Mask) (k : ℕ) :=
  if 5 ≤ k then widen f k k (k+1) else none

def Correct (f : ℕ → ℕ → Option Mask) :=
  (∀ k x, (f k x).map height = orders k x k) ∧ ∀ k x S, f k x = some S →
    IsIrreducibleCoveringSet S ∧ S.card = k

theorem Correct.heights (p : Correct f) (k n x : ℕ) :
    (widen f k n x).map height = searchOrders k n x := by
  induction n generalizing x with
  | zero => exact p.1 _ _
  | succ n ih =>
    rw [widen,searchOrders,←p.1]
    cases f k x
    · exact ih _
    · rfl

theorem Correct.value (p : Correct f) (k : ℕ) :
    (via f k).map height = hallValue k := by
  unfold via hallValue
  split
  · exact p.heights _ _ _
  · rfl

theorem Correct.sound (p : Correct f) (w : widen f k n x = some S) :
    IsIrreducibleCoveringSet S ∧ S.card = k := by
  induction n generalizing x with
  | zero => exact p.2 _ _ _ w
  | succ n ih =>
    rw [widen] at w
    split at w
    · exact ih w
    next B h => obtain rfl := Option.some.inj w; exact p.2 _ _ _ h

theorem Correct.result (p : Correct f) (h : 5 ≤ k) :
    ∃ S, via f k = some S ∧ IsIrreducibleCoveringSet S ∧ S.card = k ∧
      IsLeast (largestModulus k) (height S) ∧ height S = (erdos_1189.parts.ii.answer k).1 := by
  obtain ⟨a,t,m⟩ := hallValue_exact h
  have v := (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1
  rw [←p.value] at t
  cases e : via f k with
  | none => simp [e] at t
  | some A =>
    rw [e,Option.map_some,Option.some.injEq] at t
    rw [via,ite_eq_left h] at e
    obtain ⟨w,r⟩ := p.sound e
    rw [←t] at m
    exact ⟨_,rfl,w,r,m,m.unique v⟩

def solve (k : ℕ) := via first k

theorem first_correct : Correct first := by
  refine ⟨first_eq,fun _ _ _ h => ?_⟩
  exact ⟨(first_ok h).1,(first_ok h).2.1⟩

theorem returns (h : 5 ≤ k) :
    ∃ S, solve k = some S ∧ IsIrreducibleCoveringSet S ∧ S.card = k ∧
      IsLeast (largestModulus k) (height S) ∧ height S = (erdos_1189.parts.ii.answer k).1 :=
  first_correct.result h
end Erdos1189.Row
