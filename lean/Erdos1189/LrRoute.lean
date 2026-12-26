import Erdos1189.LrRoles
import Erdos1189.LrJoin
import Erdos1189.FbRanks

/-! Charge both loop headers, all nodes of the division tree,
and every computation on the two sides actually visited. -/
namespace Erdos1189.Sieved.Meter.Route
open Finset Grid Fixed
open scoped Classical

def routed (k n : ℕ) (D : Mask) (F : Gc.Votes) : Tally :=
  gather (pieces k D) fun i => gather (Ico 1 i.1) fun r =>
    roles k D i fun P => join n i.1 r D (block k D i) P F

theorem routed_votes (k n : ℕ) (D : Mask) (F : Gc.Votes) :
    (routed k n D F).1 = Gc.routed k n D F := by
  simp only [routed,gather_votes,roles_votes,join_votes,Gc.routed]

theorem cut_cost (k n : ℕ) (D : Mask) (i : Piece) (r : ℕ) (F : Gc.Votes)
    (pos : ∀ x ∈ D, 0 < x) :
    (roles k D i fun P => join n i.1 r D (block k D i) P F).2 ≤
      2 * 2^D.card + rate n D * ∑ P ∈ parts k D i, visits D (block k D i) P := by
  refine (roles_cost ..).trans ?_
  rw [Finset.mul_sum]
  exact Nat.add_le_add_left (sum_le_sum fun P hp =>
    join_cost n i.1 r D _ P F pos (filter_subset _ _) (mem_parts.mp hp).1) _

theorem piece_cost (k n : ℕ) (D : Mask) (i : Piece) (F : Gc.Votes)
    (pos : ∀ x ∈ D, 0 < x) (hi : i ∈ pieces k D) :
    (gather (Ico 1 i.1) fun r =>
      roles k D i fun P => join n i.1 r D (block k D i) P F).2 ≤
    1 + width k * (2 * 2^D.card) +
      rate n D * ∑ _r ∈ range (i.1+1), ∑ P ∈ parts k D i, visits D (block k D i) P := by
  have sub : Ico 1 i.1 ⊆ range (i.1+1) :=
    fun r hr => mem_range.mpr (Nat.lt_succ_of_lt (mem_Ico.mp hr).2)
  have size : (Ico 1 i.1).card ≤ width k := by
    rw [Nat.card_Ico]
    exact (Nat.sub_le ..).trans (pieces_le hi)
  rw [gather_cost,add_assoc]
  refine Nat.add_le_add_left ((sum_le_sum (fun r (_ : r ∈ Ico 1 i.1) =>
    cut_cost k n D i r F pos)).trans ?_) _
  rw [sum_add_distrib, sum_const, smul_eq_mul, ←Finset.mul_sum]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ size)
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub))

theorem routed_cost (k n : ℕ) (D : Mask) (F : Gc.Votes)
    (pos : ∀ x ∈ D, 0 < x) :
    (routed k n D F).2 ≤ 1 + D.card * (1 + width k * (2 * 2^D.card)) +
      (2*(D.card+1)+(n+1)*(D.card+1)^2) * forkVisits k D := by
  have size : (pieces k D).card ≤ D.card := card_image_le
  rw [routed,gather_cost,add_assoc]
  refine Nat.add_le_add_left ((sum_le_sum (fun i hi => piece_cost k n D i F pos hi)).trans ?_) _
  rw [sum_add_distrib,sum_const,smul_eq_mul,←Finset.mul_sum]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ size) (le_refl _)

end Erdos1189.Sieved.Meter.Route
