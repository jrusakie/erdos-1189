import Erdos1189.JdChild
import Erdos1189.HgWalk

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

namespace Pruned
open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

/-! The two counters are computed in the same pass. -/
abbrev Detail := Packet × ℕ
def gather2 (T : Finset Rect) (go : Rect → Detail) : Detail :=
  let L := T.val.map go
  let M := L.map Prod.fst
  ((best (M.bind fun p => p.1.val).toFinset, (M.map Prod.snd).sum),(L.map Prod.snd).sum)

theorem gather2_first (T : Finset Rect) (go : Rect → Detail) :
    (gather2 T go).1 = gather T (fun B => (go B).1) := by
  simp only [gather2,gather,Multiset.map_map]
  rfl

theorem gather2_count (T : Finset Rect) (go : Rect → Detail) :
    (gather2 T go).2 = ∑ B ∈ T, (go B).2 := by
  simp only [gather2,Multiset.map_map]
  rfl

theorem gather2_le {T V : Finset Rect} {go : Rect → Detail} {pre : Rect → Packet}
    (s : T ⊆ V) (w : ∀ B ∈ V, ∀ A ∈ (pre B).1, B ∈ T)
    (h : ∀ B ∈ T, (go B).1.1 = (pre B).1 ∧ (go B).1.2 ≤ (pre B).2) :
    (gather2 T go).1.1 = (gather V pre).1 ∧ (gather2 T go).1.2 ≤ (gather V pre).2 := by
  rw [gather2_first,gather_first,gather_first,gather_pay,gather_pay]
  constructor
  · congr 1
    ext A
    rw [mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨B,m,u⟩
      exact ⟨B,s m,(h B m).1 ▸ u⟩
    rintro ⟨B,m,u⟩
    have e := w B m A u
    exact ⟨B,e,by rw [(h B e).1]; exact u⟩
  exact le_trans (sum_le_sum (fun B m => (h B m).2)) (sum_le_sum_of_subset s)

def travel (f : Probe) (k : ℕ) : ℕ → Mask → Mask → Detail
  | 0,_,_ => ((∅,0),0)
  | n+1,R,D =>
    let z := gate f k D
    let a := z.1.2.card + 1
    match z.1.1 with
    | none => ((∅,a),z.2.2)
    | some G =>
      if G.card = k then (({G},a),z.2.2)
      else
        let P := pivots k G R D ∩ z.2.1
        let F := (P.image (branch G R D)).filter (admitted k)
        let pay := gather2 F fun B => travel f k n B.1 B.2
        ((pay.1.1,a + (P.card - F.card) + pay.1.2),z.2.2+pay.2)

attribute [local irreducible] gather visit gather2 travel

theorem travel_le (t : FixedTest f) (l : 5 ≤ k) (v : ∀ i ∈ D, 1 < i)
    (r : Good k R D) : (travel f k n R D).1.1 = (visit f k n R D).1 ∧
      (travel f k n R D).1.2 ≤ (visit f k n R D).2 := by
  induction n generalizing D R with
  | zero => simp [travel,visit]
  | succ n ih =>
    rw [visit,← gate_eq (f:=f) r.1.2.2,travel]
    dsimp only
    cases z : (gate f k D).1.1 with
    | none => exact ⟨rfl,le_rfl⟩
    | some G =>
      dsimp only
      split
      · exact ⟨rfl,le_rfl⟩
      · have a := z
        rw [gate_eq r.1.2.2] at a
        have s := (node_some t l v r.1.2.2 a).1
        simp only [pivots_eq s v]
        have u : kept k G R D (gate f k D).2.1 ⊆ forks k G R D :=
          fun _ m => ((kept_spec t l v r z).mp m).1
        have e := gather2_le (go:=fun B => travel f k n B.1 B.2)
          (pre:=fun B => visit f k n B.1 B.2) u
          (fun _ m _ b => kept_answer t l v r z m b)
          (fun _ m => ih (fun _ i => v _ ((fork_sub s (u m)).2.1 i)) (fork_good r.2.2 (u m)))
        exact ⟨e.1,Nat.add_le_add (Nat.add_le_add_left (kept_gap s v _) _) e.2⟩

end Pruned

end Erdos1189.Sieved
