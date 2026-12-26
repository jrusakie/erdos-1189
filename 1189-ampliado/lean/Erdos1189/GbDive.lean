import Erdos1189.GbBest

/-! Feed each surviving interval straight to the next search.
Only one selected answer from each child is needed at the join. -/
namespace Erdos1189.Fixed.Gb
open Finset Grid Transport Direct Split Tiling Shell


def dive (k : ℕ) (G : Mask) (emit : Mask → Mask → Collection) :
    ℕ → Mask → Mask → Collection
  | 0,_,_ => ∅
  | n+1,R,D =>
    if valid k R D then
      if yes G D then
        if D.card = k then ∅
        else if yes G R then ∅
        else
          let E := evades G R D
          if v : E.Nonempty then
            let d := E.min' v
            let l := dive k G emit n (insert d R) D
            let r := dive k G emit n R (D.erase d)
            best (l ∪ r)
          else ∅
      else best (emit R D)
    else ∅

theorem dive_small (k : ℕ) (G : Mask) (emit : Mask → Mask → Collection)
    (n : ℕ) (R D : Mask) : (dive k G emit n R D).card ≤ 1 := by
  cases n with
  | zero => simp [dive]
  | succ n =>
    rw [dive]
    dsimp only
    split_ifs <;> first | exact best_small _ | simp

private theorem join (S T : Finset Rect) (g : Rect → Collection) :
    (S ∪ T).biUnion g = S.biUnion g ∪ T.biUnion g := by
  ext A
  simp only [mem_biUnion,mem_union,or_and_right,exists_or]

theorem dive_eq (k : ℕ) (G : Mask) (emit : Mask → Mask → Collection)
    (n : ℕ) (R D : Mask) :
    dive k G emit n R D =
      best ((Fp.charged k G n R D).1.biUnion fun B => emit B.1 B.2) := by
  induction n generalizing R D with
  | zero => simp [dive,Fp.charged,best_empty]
  | succ n ih =>
    rw [dive,Fp.charged]
    dsimp only
    split_ifs <;> simp [best_empty,ih,join,best_union]

end Erdos1189.Fixed.Gb
