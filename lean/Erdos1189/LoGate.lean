import Erdos1189.LaGuard
import Erdos1189.JfBound

/-! A scan returns both the permission bits and the mark count. The first
descent step provides the pivot filter of its caller. -/
namespace Erdos1189.Sieved.Meter.Outer
open Finset Grid Fixed

abbrev Step := (Report × Mask × ℕ) × ℕ

variable (f : ℕ → Mask → Tally)

def fall (k : ℕ) : ℕ → Mask → Step
  | 0,D => (((some D,0),D,0),0)
  | n+1,D =>
    let ans := f k D
    let P := removable D ans.1
    if none ∈ ans.1 then
      if h : P.Nonempty then
        let z := fall k n (D.erase (P.min' h))
        ((Fixed.charge D z.1.1,P,0),ans.2+z.2)
      else (((some D,{D}),P,0),ans.2)
    else (((none,{D}),P,1),ans.2)

def gate (k : ℕ) (D : Mask) : Step :=
  if edge k < D.card then (((some D,0),D,0),0)
  else
    let F := front k D
    let a := f k F
    if none ∈ a.1 then (((some F,{F}),∅,0),a.2)
    else
      let z := fall f k (D.card-k+1) D
      let s := z.1.1
      (((if s.1 = some D ∧ k < D.card then none else s.1,F ::ₘ s.2),z.1.2),a.2+z.2)

theorem fall_eq (k n : ℕ) (D : Mask) :
    (fall f k n D).1.1 = Fixed.fall (fun k D => (f k D).1) k n D := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    rw [fall,Fixed.fall]
    dsimp only
    split
    · split
      · exact congrArg (Fixed.charge D) (ih _)
      · rfl
    · rfl

theorem fall_cost (k n : ℕ) (D : Mask) :
    (fall f k n D).2 = ((fall f k n D).1.1.2.map (fun A => (f k A).2)).sum := by
  induction n generalizing D with
  | zero => simp [fall]
  | succ n ih =>
    rw [fall]
    dsimp only
    split
    · split
      · simp only [Fixed.charge,Multiset.map_cons,Multiset.sum_cons,←ih]
      · simp
    · simp

theorem gate_eq (k : ℕ) (D : Mask) :
    (gate f k D).1 = Pruned.gate (fun k D => (f k D).1) k D := by
  rw [gate,Pruned.gate]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rw [fall]
      dsimp only
      split
      · split
        · simp only [fall_eq]
        · rfl
      · rfl

theorem gate_cost (k : ℕ) (D : Mask) :
    (gate f k D).2 = ((gate f k D).1.1.2.map (fun A => (f k A).2)).sum := by
  rw [gate]
  dsimp only
  split
  · simp
  · split
    · simp
    · simp only [Multiset.map_cons,Multiset.sum_cons,←fall_cost]

end Erdos1189.Sieved.Meter.Outer
