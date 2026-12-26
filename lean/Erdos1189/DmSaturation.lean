import Erdos1189.DmSmooth
import Erdos1189.Simpson

/-! The construction supplies an interval of cardinalities at each
sufficiently large power scale, for a single exponent per tolerance. -/
namespace Erdos1189.Dense
open Filter

def Saturation : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100000000 →
    ∃ D : ℕ, 100 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      (1 - Real.log 2 - 2*ε) * ((n:ℝ)^(600*D)) ≤ (k:ℝ) →
      (k:ℝ) ≤ (1 - Real.log 2 - ε) * ((n:ℝ)^(600*D)) →
      ∃ A, IsIrreducibleCoveringSet A ∧ A.card = k ∧ ∀ a ∈ A, a ≤ n^(600*D)

end Erdos1189.Dense
