import Erdos1189.UpperSix
/-! Example, the three lower views. Every winner contains D(12). -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

open Grid Erdos1189.Small Erdos1189.Row
variable {A B C X Y : Finset ℕ} {z : ℕ → ℕ}

theorem lower_views (l : X ⊆ U23) (x : IsCoveringSet X) : twelve ⊆ X := by
  apply forced_face (A:={3,4,6,12}) (B:={2}) (C:=twelve) (L:=144) (k:=9) (r:=1)
    (a:=bits {6,9}) (g:=bits {2,9}) (z:=bits {2,6}) (by decide) (by decide) (by decide)
    _ _ _ (by decide) (by decide) (by decide) _ _
    (fun i _ => two_letters _ i) (fun i _ => two_letters _ i) (fun i _ => two_letters _ i) l x
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold same; decide
  · unfold same; decide

def lowerMarks : Choice
  | 2 => 1 | 6 => 2 | 12 => 10 | _ => 0

theorem lower_cover : IsCoveringSet twelve := by
  apply (period_iff (U:=twelve) (by decide) (Subset.refl _)).mp
  refine ⟨lowerMarks,?_,?_⟩
  · unfold Regular; decide
  · unfold Solves
    rw [show period twelve = 12 by decide]
    decide +kernel

theorem all_before (w : IsCoveringSet X) (h : ∀ i ∈ X, i ≤ 23) : twelve ⊆ X := by
  obtain ⟨A,t,g⟩ := reduce_to_irreducible w
  have p := pool_mem g (x:=23) (fun i y => h i (t y))
  rw [pool23] at p
  exact (lower_views p g.1).trans t

theorem exact_six : IsLeast (largestModulus 6) 24 := by
  refine ⟨⟨top,upper_irred,by decide,by decide,?_⟩,?_⟩
  · exact fun i h => (by decide : ∀ j ∈ top, j ≤ 24) i h
  rintro i ⟨A,g,c,w⟩
  by_contra! h
  have t := all_before g.1 (fun _ m => (w.2 m).trans (Nat.le_of_lt_succ h))
  have b : twelve.card < A.card := by rw [c]; decide
  exact g.2 _ ⟨t,fun v => b.not_ge (card_le_card v)⟩ lower_cover

end
end Erdos1189.Pattern
