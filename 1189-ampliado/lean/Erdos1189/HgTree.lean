import Erdos1189.JaPivots
import Erdos1189.HgGather

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

/-! The tested support may lie outside the current interval. In
that case a positive answer is still a global witness at this height.
Children are required only to preserve a candidate until success. Charge one unit per admitted node. Each proposed
child not accounted for by a separate admitted node is charged
at its parent. In particular every attempted kernel is covered. -/

def visit (f : Probe) (k : ℕ) : ℕ → Mask → Mask → Packet
  | 0,_,_ => (∅,0)
  | n+1,R,D =>
    let z := node f k D
    let a := z.2.card + 1
    match z.1 with
    | none => (∅,a)
    | some G =>
      if G.card = k then ({G},a)
      else
        let P := pivots k G R D
        let F := (P.image (branch G R D)).filter (admitted k)
        let pay := gather F fun B => visit f k n B.1 B.2
        (pay.1,a + (P.card - F.card) + pay.2)

theorem visit_ok (t : FixedTest f) (l : 5 ≤ k) (v : ∀ i ∈ D, 1 < i)
    (h : Good k R D) (e : A ∈ (visit f k n R D).1) :
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ A ⊆ D := by
  induction n generalizing D R with
  | zero => simp [visit] at e
  | succ n ih =>
    rw [visit] at e
    dsimp only at e
    split at e
    · simp at e
    next G z =>
      obtain ⟨s,a,_⟩ := node_some t l v h.1.2.2 z
      split at e
      next c =>
        obtain rfl := mem_singleton.mp e
        exact ⟨a c,c,s⟩
      · dsimp only at e
        rw [pivots_eq s v] at e
        obtain ⟨B,b,i⟩ := gather_some e
        have u := (fork_sub s b).2.1
        obtain ⟨w,c,r⟩ := ih (fun _ m => v _ (u m)) (fork_good h.2.2 b) i
        exact ⟨w,c,r.trans u⟩

theorem visit_full (t : FixedTest f) (l : 5 ≤ k) (v : ∀ i ∈ D, 1 < i)
    (u : D.card < n) (w : IsIrreducibleCoveringSet A)
    (c : A.card = k) (r : R ⊆ A) (s : A ⊆ D) :
    (visit f k n R D).1.Nonempty := by
  induction n generalizing D R with
  | zero => omega
  | succ n ih =>
    rw [visit]
    dsimp only
    split
    next z => exact (node_found t w s c v z).elim
    next G z =>
      obtain ⟨d,_,a⟩ := node_some t l v (c.ge.trans (card_le_card s)) z
      split
      · exact singleton_nonempty _
      next e =>
        have block : ¬ G ⊆ A := by
          intro g
          have b : G.card < k := lt_of_le_of_ne ((card_le_card g).trans c.le) e
          exact w.2 _ ⟨g,fun h => b.not_ge (c.ge.trans (card_le_card h))⟩ (a b)
        obtain ⟨B,b,_,i,j⟩ := fork_choose w c r s d block
        have h := (fork_sub d b).2
        dsimp only
        rw [pivots_eq d v]
        refine gather_exists b ?_
        exact ih (fun _ m => v _ (h.1 m)) (lt_of_lt_of_le (card_lt_card h)
          (Nat.le_of_lt_succ u)) i j

end Erdos1189.Sieved
