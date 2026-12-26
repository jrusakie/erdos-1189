import Erdos1189.LrSides

/-! Exterior marks are generated once, before the test and the
possible intersection of the two answers. -/
namespace Erdos1189.Sieved.Meter.Route
open Finset Grid Fixed
open scoped Classical

def join (n p r : ℕ) (D B P : Mask) (F : Gc.Votes) : Tally :=
  let O := D \ B
  rows O range fun a => pair n p r O P (B \ P) a F

theorem join_votes (n p r : ℕ) (D B P : Mask) (F : Gc.Votes) :
    (join n p r D B P F).1 = Gc.join n p r D B P F := by
  simp only [join,rows_votes,pair_votes,Gc.join]

noncomputable def visits (D B P : Mask) :=
  (allMarks (D \ B)).card * (1 + (allMarks P).card + (allMarks (B \ P)).card)

theorem join_cost (n p r : ℕ) (D B P : Mask) (F : Gc.Votes)
    (pos : ∀ x ∈ D, 0 < x) (bd : B ⊆ D) (pb : P ⊆ B) :
    (join n p r D B P F).2 ≤ rate n D * visits D B P := by
  have o : D \ B ⊆ D := sdiff_subset
  have q : B \ P ⊆ D := sdiff_subset.trans bd
  have cap : (D \ B).card + 1 + 1 ≤ rate n D := by
    have := card_le_card o
    unfold rate
    omega
  unfold join
  refine (rows_cost _ _ _ _ (fun x hx => pos x (o hx)) (fun x _ => (card_range x).le)
    (fun a => pair_cost n p r a F pos o (pb.trans bd) q)).trans ?_
  unfold visits
  rw [←add_assoc, ←add_assoc]
  refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.add_le_add_right cap _) _)).trans_eq ?_
  ring

end Erdos1189.Sieved.Meter.Route
