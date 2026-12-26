import Erdos1189.LbTest
import Erdos1189.FrLiteral

namespace Erdos1189.Sieved.Meter
open Finset Grid Fixed
open scoped Classical

variable {α : Type} [DecidableEq α] {a f : α → ℕ} {ds : List α} {A : α → Mask}

theorem key_leaf (pay : (α → ℕ) → Tally) (m : f ∈ leaves A ds a) :
    (pay f).2 ≤ (choose A pay ds a).2 := by
  induction ds generalizing a with
  | nil =>
    rw [leaves,mem_singleton] at m
    rw [m,choose]
    exact Nat.le_add_left _ _
  | cons i ds ih =>
    rw [leaves,mem_biUnion] at m
    obtain ⟨r,h,t⟩ := m
    rw [choose,gather_cost]
    exact le_trans (ih t) (le_trans
      (single_le_sum (f:=fun r => (choose A pay ds (Function.update a i r)).2)
        (fun _ _ => Nat.zero_le _) h) (Nat.le_add_left _ _))

theorem mark_leaf (k : ℕ) (c : Piece → ℕ) (pay : Grid.Choice → Tally)
    (ds : List ℕ) (S : Mask) (a : Grid.Choice) (b : Piece → ℕ) :
    (guarded k c ds S a b).card ≤ (mark k c pay ds S a b).2 := by
  induction ds generalizing S a b with
  | nil =>
    simp only [guarded,mark,Gc.clear_eq]
    split <;> simp
  | cons d ds ih =>
    simp only [guarded,mark,Gc.clear_eq]
    split
    · rw [gather_cost]
      exact card_biUnion_le.trans
        ((sum_le_sum (fun r _ => ih _ _ _)).trans (Nat.le_add_left _ _))
    · simp

theorem centered_leaf (k n : ℕ) (D : Mask) (F : Gc.Votes) :
    (safeMarks k D (fun _ => 0)).card ≤ (centered k n D F).2 := by
  have z : (fun _ => 0) ∈ leaves (fun i : Piece => range i.1) (labels k D) (fun _ => 0) := by
    rw [leaves_cube (show (labels k D).Nodup from List.nodup_dedup _),label_set]
    exact Fr.zero_key k D
  refine le_trans ?_ (key_leaf (arm k n D F) z)
  exact mark_leaf .. 

theorem test_leaf (k : ℕ) (D : Mask) :
    (safeMarks k D (fun _ => 0)).card ≤ (test k D).2 := by
  have h := centered_leaf k (period D) D {none}
  simp only [test]
  split <;> simp only [vote] <;> omega

theorem test_one (k : ℕ) (D : Mask) : 1 ≤ (test k D).2 := by
  simp only [test]
  split <;> dsimp only <;> omega

end Erdos1189.Sieved.Meter
