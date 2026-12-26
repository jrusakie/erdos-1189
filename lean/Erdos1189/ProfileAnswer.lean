import Erdos1189.ProfileLearn
namespace Erdos1189.Profile
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}
variable {f : ℕ → Mask} {Q : Mask → Prop} [DecidablePred Q] {B : Raw R} {M : List Index}
    {G : Mask} {y₀ : Index}

/-! Final evaluator. No test on the full binary matrix is executed,
and learning stops with the first optimal set. -/

def box (k x : ℕ) := (inspect k x (k+1)).2.1

def solve (k : ℕ) := Row.via box k

theorem same_box : box = Row.inBox := by
  funext k x
  rw [box,equation (Global.enough k x)]
  rfl

theorem reaches (k x : ℕ) : Reached k x (box k x) := by
  rw [same_box]
  exact Row.reached k x

theorem correct_box : Row.Correct box := by
  rw [same_box]
  exact inBox_correct

theorem returns (h : 5 ≤ k) :
    ∃ S, solve k = some S ∧ IsIrreducibleCoveringSet S ∧ S.card = k ∧
      IsLeast (largestModulus k) (height S) ∧ height S = (erdos_1189.parts.ii.answer k).1 :=
  correct_box.result h

theorem equivalence (k : ℕ) :
    solve k = Row.unbranched k ∧ (solve k).map height = hallValue k :=
  ⟨by rw [solve,same_box]; rfl,correct_box.value k⟩

end Erdos1189.Profile
