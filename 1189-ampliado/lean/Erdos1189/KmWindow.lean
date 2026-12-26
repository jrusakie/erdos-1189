import Erdos1189.KmData
import Erdos1189.Simpson

/-! A window at every height from the explicit floor onwards. -/
namespace Erdos1189.Dense.Km
open Finset Filter
open scoped Classical
noncomputable section

def Reaches : Prop :=
  ∀ᶠ u in atTop, ∀ n : ℕ, floorN u ≤ n → ∀ k : ℕ,
    (1-Real.log 2 - 2*eps u)*((n^(600*D u):ℕ):ℝ) ≤ k →
    (k:ℝ) ≤ (1-Real.log 2 - eps u)*((n^(600*D u):ℕ):ℝ) →
    ∃ A, IsIrreducibleCoveringSet A ∧ A.card = k ∧ ∀ x ∈ A, x ≤ n^(600*D u)

end
end Erdos1189.Dense.Km
