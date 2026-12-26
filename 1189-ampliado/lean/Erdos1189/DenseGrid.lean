import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Defs

/-! Discretization in powers of n, with X = n^(600D). -/
namespace Erdos1189.Dense
open Finset Filter
open scoped Classical
noncomputable section

abbrev BandSet := Finset ℕ
abbrev Pattern := Finset BandSet

def band (n i : ℕ) : BandSet := (Ioc (n^i) (n^(i+1))).filter Nat.Prime
def mass (i : ℕ) := Real.log (((i:ℝ)+1) / i)
def weight (v : BandSet) := ∏ i ∈ v, mass i
def pairs (D : ℕ) (V : Pattern) := V.filter fun v => v.card = 2 ∧ ∀ i ∈ v, 200*D < i

structure Good (D : ℕ) (V : Pattern) : Prop where
  large : 100 ≤ D
  length : ∀ v ∈ V, 2 ≤ v.card
  separated : ∀ v ∈ V, ∀ i ∈ v, 100 ≤ i ∧ i+101 ≤ 300*D ∧
    (i+101 ≤ 200*D ∨ 200*D+100 ≤ i)
  residual : ∀ v ∈ V, (∑ i ∈ v, i) + 3*v.card + 100 ≤ 600*D
  stop : ∀ v ∈ V, ∀ i ∈ v, 600*D + 100 ≤ (∑ j ∈ v, j) + i
  small : ∀ v ∈ V, 400*D + 100 ≤ ∑ j ∈ v, j
  anti : ∀ v ∈ V, ∀ w ∈ V, v ⊆ w → v = w
  lone : ∀ v ∈ V, 3 ≤ v.card → ∀ i ∈ v, 200*D < i → ∀ j ∈ v, j ≤ i

def Abundant (ε : ℝ) (D : ℕ) (V : Pattern) : Prop :=
  Good D V ∧ 1 - Real.log 2 - ε ≤ ∑ v ∈ V, weight v ∧
    (∑ v ∈ V, weight v) ≤ 1 - Real.log 2 ∧
    (1:ℝ)/100000 ≤ ∑ v ∈ pairs D V, weight v

end
end Erdos1189.Dense
