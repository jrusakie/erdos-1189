import Erdos1189.LearnRows
import Erdos1189.DiagonalValue
/-! An optimum and the answer of the formal statement. -/
namespace Erdos1189.Row
open Finset Erdos1189.Span Erdos1189.Phase
variable {Z : Type} {L k m i j n r d : ℕ} {u v : List ℕ} {S T U D : Finset ℕ}
    {b c e : Index} {ξ : ℂ}

open Grid Transport Transport.Direct
variable {A B C G W : Mask} {P F : Collection} {x : ℕ}
    {Q : Mask → Prop} [DecidablePred Q] {R : Mask → Prop} {rel : ℕ → ℕ → Prop}


def inBox (k x : ℕ) := (assessRows k x).2.1

theorem reached (k x : ℕ) : Reached k x (inBox k x) := by
  obtain ⟨_,w⟩ := finite_rep k x
  exact (rounds w).2.1

theorem inBox_correct : Correct inBox := by
  constructor
  · intro k x
    have r := reached k x
    cases t : inBox k x with
    | none =>
      rw [t] at r
      cases g : orders k x k with
      | none => rfl
      | some n =>
        obtain ⟨l,e⟩ := (orders_iff (le_refl k)).mp g
        exact ((r n l.1).not_ge e).elim
    | some A =>
      rw [t] at r
      obtain ⟨_,_,u,l⟩ := r
      exact ((orders_iff (le_refl k)).mpr ⟨l,u⟩).symm
  intro k x A t
  have r := reached k x
  rw [t] at r
  exact ⟨r.1,r.2.1⟩

def unbranched (k : ℕ) := via inBox k

theorem unbranched_exact (h : 5 ≤ k) :
    ∃ S, unbranched k = some S ∧ IsIrreducibleCoveringSet S ∧ S.card = k ∧
      IsLeast (largestModulus k) (height S) ∧ height S = (erdos_1189.parts.ii.answer k).1 :=
  inBox_correct.result h

end Erdos1189.Row
