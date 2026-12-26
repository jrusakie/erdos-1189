import Erdos1189.DaRealize
import Erdos1189.DcCritical

namespace Erdos1189.Dense
open Finset Filter Topology Dc
open scoped Classical
noncomputable section

/-! The density theorem and its consequences for the first component
of the pointwise answer, with no freestanding construction hypothesis. -/

theorem saturation : Saturation :=
  realize_window fun _ h => h.critical

theorem asymptotic_minimum :
    Tendsto (fun k : ℕ => (((erdos_1189.parts.ii.answer k).1 : ℕ):ℝ) / k)
      atTop (𝓝 ((1-Real.log 2)⁻¹)) :=
  minimum_limit saturation

theorem missing_limit :
    Tendsto (fun k : ℕ => (((smooth (erdos_1189.parts.ii.answer k).1).card - k : ℕ):ℝ) / k)
      atTop (𝓝 0) :=
  minimum_missing saturation

theorem minimizers_dense {ε : ℝ} (t : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n, IsLeast (largestModulus k) n →
      ∀ A : Finset ℕ, IsIrreducibleCoveringSet A → A.card = k → IsGreatest (A : Set ℕ) n →
        A ⊆ smooth n ∧ (((smooth n \ A).card:ℝ) / k < ε) :=
  all_minimizers saturation t

end
end Erdos1189.Dense
