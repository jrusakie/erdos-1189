import Erdos1189.LaRows

/-! A pair charges one test of the left answer for each exterior
assignment. The right search only runs when that answer is nonempty. -/
namespace Erdos1189.Sieved.Meter.Route
open Finset Grid Fixed
open scoped Classical

def side (n p r : ℕ) (v : Bool) (O P : Mask) (a : Grid.Choice) (F : Gc.Votes) : Tally :=
  rows P (Gc.options p r v) (fun b =>
    score n (Gc.toward p r v) (O ∪ P) (mergeMarks O a b) F)

theorem side_votes (n p r : ℕ) (v : Bool) (O P : Mask)
    (a : Grid.Choice) (F : Gc.Votes) :
    (side n p r v O P a F).1 = Gc.side n p r v O P a F := by
  rw [side,rows_votes]
  rfl

def rate (n : ℕ) (D : Mask) := 2 * (D.card+1) + (n+1)*(D.card+1)^2

variable {D O P Q : Mask}

theorem side_cost (n p r : ℕ) (v : Bool) (a : Grid.Choice) (F : Gc.Votes)
    (pos : ∀ x ∈ D, 0 < x) (o : O ⊆ D) (s : P ⊆ D) :
    (side n p r v O P a F).2 ≤ rate n D * (allMarks P).card := by
  unfold side
  refine (rows_cost _ _ _ ((n+1)*(D.card+1)^2) (fun x hx => pos x (s hx))
    (fun x _ => (card_filter_le ..).trans (card_range x).le) ?_).trans ?_
  · intro b
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.succ_le_succ (card_le_card (union_subset o s))) _)
  · apply Nat.mul_le_mul_right
    have := card_le_card s
    unfold rate
    omega

def pair (n p r : ℕ) (O P Q : Mask) (a : Grid.Choice) (F : Gc.Votes) : Tally :=
  let left := side n p r true O P a F
  if left.1 = ∅ then (∅,1+left.2)
  else
    let right := side n p r false O Q a F
    (left.1 ∩ right.1,1+left.2+right.2)

theorem pair_votes (n p r : ℕ) (O P Q : Mask) (a : Grid.Choice) (F : Gc.Votes) :
    (pair n p r O P Q a F).1 =
      let left := Gc.side n p r true O P a F
      if left = ∅ then ∅ else left ∩ Gc.side n p r false O Q a F := by
  simp only [pair,apply_ite Prod.fst,side_votes]

theorem pair_cost (n p r : ℕ) (a : Grid.Choice) (F : Gc.Votes)
    (pos : ∀ x ∈ D, 0 < x) (o : O ⊆ D) (s : P ⊆ D) (t : Q ⊆ D) :
    (pair n p r O P Q a F).2 ≤
      1 + rate n D * (allMarks P).card + rate n D * (allMarks Q).card := by
  have l := side_cost n p r true a F pos o s
  simp only [pair,apply_ite Prod.snd]
  split
  · exact (Nat.add_le_add_left l _).trans (Nat.le_add_right ..)
  · exact Nat.add_le_add (Nat.add_le_add_left l _) (side_cost n p r false a F pos o t)

end Erdos1189.Sieved.Meter.Route
