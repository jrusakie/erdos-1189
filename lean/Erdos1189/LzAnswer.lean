import Erdos1189.LcAnswer
import Erdos1189.LsCompare
import Erdos1189.LsClean
import Erdos1189.LsCells

/-! Generating all assignments without single-class containment,
even up to incidence permutations of arbitrary common periods.
The comparison covers a necessary condition, not just covers. -/
namespace Erdos1189.Sieved.Meter.Symmetry
open Finset Grid Fixed Filter Transport Direct
open scoped Classical

theorem incidence :
    ∃ b : ℕ, 0 < b ∧ ∀ L : ℕ, ∀ᶠ k : ℕ in atTop,
      ∀ D : Mask, IsIrreducibleCoveringSet D → D.card = k →
      IsLeast (largestModulus k) (height D) →
      ∀ R : Finset Grid.Choice,
      (∀ a ∈ allMarks D, Spare.Independent D a → ∃ w ∈ R, Related D w a) →
      (total k * L^k)^b * (Nat.log 2 k)^k < R.card^b := by
  obtain ⟨b,t,u⟩ := on_minimizers
  refine ⟨b,t,fun L => ?_⟩
  filter_upwards [u L] with k v
  intro D h c l R r
  apply v D h c l R
  intro a m
  obtain ⟨e,g⟩ := mem_filter.mp m
  obtain ⟨w,p,q⟩ := r a e ((Spare.clear_iff h.1.1).mp g)
  exact ⟨w,p,related_moves q⟩

end Erdos1189.Sieved.Meter.Symmetry
