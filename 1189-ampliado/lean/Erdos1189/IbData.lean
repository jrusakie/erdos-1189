import Erdos1189.IaTask

/-! Executable operations for a common digit reduction. On contraction
the new row is present in exactly the subfamilies containing all users.
It has its own identifier even when two supports agree. -/
namespace Erdos1189.Rapid
open Finset

namespace Ib

variable {I J : Type}

def users [DecidableEq J] (S : I → Finset J) (A : Finset I) (j : J) :=
  A.filter fun i => j ∈ S i

def candidates [DecidableEq J] (D : J → Finset ℕ) (S : I → Finset J)
    (U : Finset J) (A : Finset I) :=
  U.filter fun j => (users S A j).card ≤ (D j).card

def merged [DecidableEq J] (S : I → Finset J) (R : Finset I) : Option I → Finset J
  | none => R.biUnion S
  | some i => S i

def contract [DecidableEq I] (R B : Finset I) :=
  ((B \ R).image some) ∪ (if R ⊆ B then {none} else ∅)

end Ib

def reduce {J Y : Type} [DecidableEq J] (D : J → Finset ℕ)
    (pick : ∀ F : Finset J, F.Nonempty → ↥F) (leaf : Batch J Y) :
    ℕ → Batch J Y
  | 0, _, _, S, U, A, B => leaf S U A B
  | n+1, _, _, S, U, A, B =>
    let E := Ib.candidates D S U A
    if h : E.Nonempty then
      let j := (pick E h).1
      let R := Ib.users S A j
      if R.card = (D j).card then
        reduce D pick leaf n (Ib.merged S R) (U.erase j)
          (Ib.contract R A) (fun y => Ib.contract R (B y))
      else
        reduce D pick leaf n S (U.erase j) (A \ R) (fun y => B y \ R)
    else leaf S U A B

end Erdos1189.Rapid
