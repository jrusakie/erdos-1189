import Erdos1189.LaCenter
import Erdos1189.LrRoute

/-! The two passes, with a fee for every visited prefix, failed prefix
or choice node, and the full rectangle for every requested sweep. -/
namespace Erdos1189.Sieved.Meter
open Finset Grid Fixed
open scoped Classical

def vote (k n : ℕ) (D : Mask) (F : Gc.Votes) : Tally :=
  let u := centered k n D F
  let v := Route.routed k n D F
  (u.1 ∪ v.1, 1 + u.2 + v.2)

def test (k : ℕ) (D : Mask) : Tally :=
  let n := period D
  let z := vote k n D {none}
  if none ∈ z.1 then
    let a := vote k n D (probes D)
    (a.1,1+z.2+a.2)
  else (∅,1+z.2)

theorem vote_votes (k n : ℕ) (D : Mask) (F : Gc.Votes) :
    (vote k n D F).1 = Gc.vote k n D F := by
  simp only [vote,centered_votes,Route.routed_votes,Gc.vote]

theorem test_votes : (fun k D => (test k D).1) = Gc.test := by
  funext k D
  simp only [test,Gc.test,vote_votes]
  split <;> rfl

def headers (s w : ℕ) := 2 + s * (1 + w * (2 * 2^s))
def rectangle (s n : ℕ) := 2*(s+1)+(n+1)*(s+1)^2

theorem vote_bound (k n : ℕ) (D : Mask) (F : Gc.Votes) (pos : ∀ x ∈ D, 0 < x) :
    (vote k n D F).2 ≤ headers D.card (width k) +
      rectangle D.card n * (centerVisits k D + forkVisits k D) := by
  have a := centered_cost k n D F pos
  have b := Route.routed_cost k n D F pos
  simp only [vote,headers,rectangle,mul_add _ (centerVisits k D)]
  omega

theorem test_bound (k : ℕ) (D : Mask) (pos : ∀ x ∈ D, 0 < x) :
    (test k D).2 ≤ 1 + 2*(headers D.card (width k) +
      rectangle D.card (period D) * (centerVisits k D + forkVisits k D)) := by
  have a := vote_bound k (period D) D {none} pos
  have b := vote_bound k (period D) D (probes D) pos
  simp only [test]
  split <;> dsimp only <;> omega

end Erdos1189.Sieved.Meter
