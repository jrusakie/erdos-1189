import Erdos1189.FaLists
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Finite upper prices for avoiding every earlier divisor. These
sets are only used to bound a comparison class. -/
namespace Erdos1189.Sieved.Meter.Spare
open Finset Grid Fixed
open scoped Classical
noncomputable section

def low (d Y : ℕ) := (Icc 1 Y).filter (fun t => t ∣ d)
def base (d Y : ℕ) := (low d Y).lcm id
def fee (d H B : ℕ) : ℝ :=
  ∑ h ∈ Icc 1 H, ∑ g ∈ Ioc B d, if h*g ∣ d then (1:ℝ) / g else 0

def Ready (d H B : ℕ) : Prop :=
  ∃ M : ℕ, M ∣ d ∧ M ≤ H ∧ (∀ g : ℕ, 1 < g → g ∣ d / M → B < g) ∧
    fee d H B ≤ 1 / 2

def free (D : Mask) (a : Grid.Choice) (d : ℕ) :=
  (range d).filter fun z => ∀ e ∈ D, e < d → e ∣ d → ¬ z ≡ a e [MOD e]

end
end Erdos1189.Sieved.Meter.Spare
