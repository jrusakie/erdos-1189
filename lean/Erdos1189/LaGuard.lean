import Erdos1189.GcScan

/-! A continuation is evaluated once per element of its input, even if
several continuations return the same votes and the same charge. -/
namespace Erdos1189.Sieved.Meter
open Finset Grid Fixed

abbrev Tally := Gc.Votes × ℕ

def gather {α : Type} (I : Finset α) (next : α → Tally) : Tally :=
  let L := I.val.map next
  ((L.bind (fun x => x.1.val)).toFinset, 1 + (L.map Prod.snd).sum)

theorem gather_votes {α : Type} (I : Finset α) (next : α → Tally) :
    (gather I next).1 = I.biUnion fun i => (next i).1 := by
  ext o
  simp [gather]

theorem gather_cost {α : Type} (I : Finset α) (next : α → Tally) :
    (gather I next).2 = 1 + ∑ i ∈ I, (next i).2 := by
  simp only [gather,Multiset.map_map]
  rfl

/-- Count every guard, including the first failed guard. -/
def mark (k : ℕ) (c : Piece → ℕ) (pay : Grid.Choice → Tally) :
    List ℕ → Mask → Grid.Choice → (Piece → ℕ) → Tally
  | [],S,a,_ =>
    if Gc.clear S a then
      let z := pay a
      (z.1,1+z.2)
    else (∅,1)
  | d::ds,S,a,b =>
    if Gc.clear S a then
      gather (Fm.available k c b d) fun r =>
        mark k c pay ds (insert d S) (Function.update a d r) (Fm.rest k c b d r)
    else (∅,1)

theorem mark_votes (k : ℕ) (c : Piece → ℕ) (pay : Grid.Choice → Tally)
    (ds : List ℕ) (S : Mask) (a : Grid.Choice) (b : Piece → ℕ) :
    (mark k c pay ds S a b).1 = Gc.mark k c (fun f => (pay f).1) ds S a b := by
  induction ds generalizing S a b with
  | nil => rw [mark,Gc.mark]; split <;> rfl
  | cons d ds ih =>
    rw [mark,Gc.mark]
    split
    · simp only [gather_votes,ih]
    · rfl

end Erdos1189.Sieved.Meter
