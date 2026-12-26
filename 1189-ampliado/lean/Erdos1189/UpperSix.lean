import Erdos1189.ForcingTriangle
import Erdos1189.Single
/-! Example, the three upper views. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

open Grid
variable {A B C X Y : Finset ℕ} {z : ℕ → ℕ}

def top : Mask := {2,3,4,6,8,24}

def bits (D : Mask) (i : ℕ) := if i ∈ D then 2 else 1

theorem two_letters (D : Mask) (i : ℕ) : 0 < bits D i ∧ bits D i ≤ 1+1 := by
  unfold bits
  split <;> decide

def topMarks : Choice
  | 2 => 1 | 6 => 2 | 8 => 2 | 24 => 22 | _ => 0

theorem top_cover : IsCoveringSet top := by
  apply (period_iff (U:=top) (by decide) (Subset.refl _)).mp
  refine ⟨topMarks,?_,?_⟩
  · unfold Regular; decide
  · unfold Solves
    rw [show period top = 24 by decide]
    decide +kernel

theorem upper_views (l : X ⊆ top) (x : IsCoveringSet X) : top ⊆ X := by
  apply forced_face (A:={3,6,8,24}) (B:={2,4}) (C:=top) (L:=24) (k:=6) (r:=1)
    (a:=bits {3}) (g:=bits {3,4,8}) (z:=bits {3,4}) (by decide) (by decide) (by decide)
    _ _ _ (by decide) (by decide) (by decide) _ _
    (fun i _ => two_letters _ i) (fun i _ => two_letters _ i) (fun i _ => two_letters _ i) l x
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold same; decide
  · unfold same; decide

theorem upper_irred : IsIrreducibleCoveringSet top :=
  ⟨top_cover,fun _ s w => s.2 (upper_views s.1 w)⟩

end
end Erdos1189.Pattern
