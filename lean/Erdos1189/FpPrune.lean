import Erdos1189.FpCredit

/-! A charge attached to the same zones as the original subdivision.
At equality of size and rank the upper endpoint is the only candidate. -/
namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}
variable {f : Probe}

namespace Fp

/-- Count calls to dispatch, without charging the output of one
matching twice when its evading pivots are tested and selected.
One call for each yes, one for producing its witness if needed.
A cached matching can use fewer calls. -/
def charged (k : ℕ) (G : Mask) : ℕ → Mask → Mask → Finset Rect × ℕ
  | 0,_,_ => (∅,0)
  | n+1,R,D =>
    if valid k R D then
      if yes G D then
        if D.card = k then (∅,1)
        else if yes G R then (∅,2)
        else
          let E := evades G R D
          if v : E.Nonempty then
            let d := E.min' v
            let l := charged k G n (insert d R) D
            let r := charged k G n R (D.erase d)
            (l.1 ∪ r.1,3 + l.2 + r.2)
          else (∅,3)
      else ({(R,D)},1)
    else (∅,0)

theorem stop_equal (h : D.card = k) (t : yes G D = true) :
    carve k G n R D = ∅ := by
  apply eq_empty_of_forall_notMem
  intro B g
  obtain ⟨v,_,s,u⟩ := carve_sound g
  have e := eq_of_subset_of_card_le s (h.le.trans v.2.2)
  exact u (e.symm ▸ yes_iff.mp t)

theorem charged_eq (k : ℕ) (G : Mask) (n : ℕ) (R D : Mask) :
    (charged k G n R D).1 = carve k G n R D := by
  induction n generalizing R D with
  | zero => rfl
  | succ n ih =>
    rw [charged]
    split
    next v =>
      split
      next y =>
        split
        next h => exact (stop_equal h y).symm
        rw [carve,ite_eq_left v,ite_eq_left y]
        split
        · rfl
        · dsimp only
          split
          · dsimp only
            rw [ih,ih]
          · rfl
      next y => rw [carve,ite_eq_left v,ite_eq_right y]
    next v => rw [carve,ite_eq_right v]

theorem same_zones (k : ℕ) (G R D : Mask) :
    (charged k G (D.card+1) R D).1 = zones k G R D := charged_eq ..

end Fp

end
end Erdos1189.Fixed
