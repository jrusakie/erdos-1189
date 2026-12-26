import Erdos1189.FaTrace

/-! The center generator branches on a mark at the next label.
Only the counter of that label's block can change. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

namespace Fm

def cost (k : ℕ) (c : Piece → ℕ) (d r : ℕ) (i : Piece) : ℕ :=
  if tag k d = i ∧ r % i.1 ≠ c i then 1 else 0

def available (k : ℕ) (c b : Piece → ℕ) (d : ℕ) :=
  (range d).filter fun r => cost k c d r (tag k d) ≤ b (tag k d)

def rest (k : ℕ) (c b : Piece → ℕ) (d r : ℕ) (i : Piece) :=
  b i - cost k c d r i

def generate (k : ℕ) (c : Piece → ℕ) : List ℕ → (Piece → ℕ) → Finset Grid.Choice
  | [], _ => {fun _ => 0}
  | d :: ds, b =>
    (available k c b d).biUnion fun r =>
      (generate k c ds (rest k c b d r)).image fun a => Function.update a d r

end Fm

def valMarks (k : ℕ) (D : Mask) (c : Piece → ℕ) : Finset Grid.Choice :=
  Fm.generate k c (D.sort (· ≤ ·)) (fun _ => 2 * (threshold k - 1))

end
end Erdos1189.Fixed
