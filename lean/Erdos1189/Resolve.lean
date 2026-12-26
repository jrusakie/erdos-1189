import Erdos1189.Interdict
import Erdos1189.Decision
/-! An optimum, the direct evaluator, and the dual level at the literal
first coordinate of the Formal Conjectures answer. -/
namespace Erdos1189.Transport.Direct
open Finset Grid
variable {A B C D G M R U T : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}


theorem answers (h : 5 ≤ k) :
    evaluate k = some (erdos_1189.parts.ii.answer k).1 ∧
    IsGreatest (levels k) (erdos_1189.parts.ii.answer k).1 ∧
    ∃ A, solve k = some A ∧ IsIrreducibleCoveringSet A ∧ A.card = k ∧
      height A = (erdos_1189.parts.ii.answer k).1 ∧
      ∀ i ∈ largestModulus k, height A ≤ i := by
  obtain ⟨A,s,w,c,o⟩ := decisive h
  have e := (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1
  refine ⟨?_,dual_exact e,A,s,w,c,o.unique e,o.2⟩
  rw [evaluate,s,Option.map_some,o.unique e]

theorem checked (h : 5 ≤ k) :
    (erdos_1189.parts.ii.answer k).1 = n ↔
      ∃ A P, attains k n A = true ∧ denies k (n-1) P = true := by
  rw [←certificate]
  have e := (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1
  exact ⟨fun u => u ▸ e,fun t => e.unique t⟩

end Erdos1189.Transport.Direct
