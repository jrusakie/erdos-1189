import Erdos1189.PackedValue
namespace Erdos1189.Packed
open Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}
variable {F : Device → Device} {P : Readout → Readout} {M N : Readout}

/-! Optimize by compressed contractions only. All certified passes
give the very same height and optimizer. -/

variable {C : Passes}

def raiseTo (A : Passes) (k : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | n+1,x => if amount A k x = 0 then raiseTo A k n (2*x) else x

def ceiling (A : Passes) (k : ℕ) := raiseTo A k k (k+1)

def winner (A : Passes) (k : ℕ) :=
  let x := ceiling A k
  Indicator.pick (sites k x) k (tableAt A k x)

def rule (A : Passes) (k : ℕ) :=
  if 5 ≤ k then some (Transport.Direct.height (winner A k)) else none

theorem same_ceiling (c : certified C) (k : ℕ) : ceiling C k = heightBound k := by
  have e (n x : ℕ) : raiseTo C k n x = growTo k n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [raiseTo,growTo,exact_at c,ih]
  exact e _ _

theorem same_winner (c : certified C) (k : ℕ) : winner C k = best k := by
  obtain ⟨d,v,_⟩ := site_ok k (heightBound k)
  obtain ⟨f,g⟩ := c k (heightBound k)
  simp only [winner,same_ceiling c]
  exact same_pick d v f g le_rfl

theorem attained (c : certified C) (h : 5 ≤ k) :
    IsCoveringSet (winner C k) ∧ (winner C k).card = k ∧
    (∀ i ∈ winner C k, ¬IsCoveringSet ((winner C k).erase i)) ∧
    IsLeast (largestModulus k) (Transport.Direct.height (winner C k)) := by
  rw [same_winner c]
  obtain ⟨a,b,t,_⟩ := Orbit.attained h
  exact ⟨a,b,t,(Orbit.optimal h).2.2⟩

theorem returns (c : certified C) (h : 5 ≤ k) :
    rule C k = some (erdos_1189.parts.ii.answer k).1 := by
  rw [rule,same_winner c]
  exact Orbit.returns h

end
end Erdos1189.Packed
