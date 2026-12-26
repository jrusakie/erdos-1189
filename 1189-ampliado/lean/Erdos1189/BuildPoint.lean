import Erdos1189.BuildFast
namespace Erdos1189.Synthesis
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape Erdos1189.Indicator Erdos1189.Krylov
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register
variable {X Y V R : Device} {P₀ Q₀ : Readout}

/-! Parameter-only rule by three symmetric projections and contractions.
One adaptive ceiling suffices for reconstruction and all smaller boxes. -/

open Transport.Direct

def amount (k x : ℕ) :=
  let u := sites k x
  limit u (readout u k) k x

def expandTo (k : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | n+1,x => if amount k x = 0 then expandTo k n (2*x) else x

def optimizer (k : ℕ) :=
  let u := sites k (expandTo k k (k+1))
  Indicator.pick u k (readout u k)

def rule (k : ℕ) :=
  if 5 ≤ k then some (height (optimizer k)) else none

theorem measure (k x : ℕ) : amount k x = RankGap.mass k x := by
  obtain ⟨d,v,c⟩ := site_ok k x
  exact count d v le_rfl le_rfl c

theorem threshold : IsLeast (largestModulus k) x ↔
    0 < amount k x ∧ amount k (x-1) = 0 := by
  rw [measure,measure,Nat.cast_pos,Nat.cast_eq_zero,RankGap.exact_at]

theorem through (k x : ℕ) :
    amount k x < amount k (x+1) ↔ x+1 ∈ largestModulus k := by
  rw [measure,measure,Nat.cast_lt,RankGap.through]

theorem population (k : ℕ) :
    amount k (3 * 2^(k-3)) = irreducibleCount k := by
  rw [measure,RankGap.all]

theorem coincide (k n x : ℕ) : expandTo k n x = RankGap.ceiling k n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [expandTo,RankGap.ceiling,measure,Nat.cast_eq_zero,ih]

theorem optimal (h : 5 ≤ k) :
    IsIrreducibleCoveringSet (optimizer k) ∧ (optimizer k).card = k ∧
    IsLeast (largestModulus k) (height (optimizer k)) := by
  let x := expandTo k k (k+1)
  have f : 0 < amount k x := by
    rw [measure,Nat.cast_pos]
    unfold x
    rw [coincide]
    exact RankGap.ready h
  obtain ⟨d,v,c⟩ := site_ok k x
  obtain ⟨p,q,_,m⟩ := witness d v le_rfl c f
  exact ⟨p,q,m⟩

theorem attained (h : 5 ≤ k) :
    IsCoveringSet (optimizer k) ∧ (optimizer k).card = k ∧
    (∀ i ∈ optimizer k, ¬IsCoveringSet ((optimizer k).erase i)) ∧
    (∀ B, IsIrreducibleCoveringSet B → B.card = k → height (optimizer k) ≤ height B) := by
  obtain ⟨i,t,l⟩ := optimal h
  exact ⟨i.1,t,(irreducible_iff_deletions.mp i).2,
    fun B b g => l.2 ⟨B,b,g,at_height b.1.nonempty⟩⟩

theorem returns (h : 5 ≤ k) :
    rule k = some (erdos_1189.parts.ii.answer k).1 := by
  rw [rule,ite_eq_left h]
  exact congrArg some ((optimal h).2.2.unique
    (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1)

end
end Erdos1189.Synthesis
