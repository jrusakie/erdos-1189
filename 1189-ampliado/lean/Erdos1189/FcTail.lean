import Erdos1189.FdCount

/-! Weighted tails. A descent can make one new test at every lost
label. The linear weight is summable against the geometric rank drop. -/
namespace Erdos1189.Fixed
open Finset Grid Shell
open scoped Classical
noncomputable section

namespace Fc

def charge (k : ℕ) (D : Mask) := D.card+2-k

variable {k n : ℕ} {U : Mask}

theorem union_le (f : Mask → ℕ) (A B : Finset Mask) :
    ∑ D ∈ A ∪ B, f D ≤ (∑ D ∈ A, f D) + ∑ D ∈ B, f D := by
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

theorem many_le (f : Mask → ℕ) (A : Finset Mask) (F : Mask → Finset Mask) :
    ∑ D ∈ A.biUnion F, f D ≤ ∑ C ∈ A, ∑ D ∈ F C, f D := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert C A h ih =>
    rw [biUnion_insert,sum_insert h]
    exact (union_le f _ _).trans (Nat.add_le_add_left ih _)

theorem one_rank (k : ℕ) (U : Mask) :
    ∑ D ∈ powersetCard k U, charge k D = 2 * U.card.choose k := by
  have e : ∑ D ∈ powersetCard k U, charge k D = ∑ _D ∈ powersetCard k U, 2 := by
    refine sum_congr rfl fun D h => ?_
    rw [charge,(mem_powersetCard.mp h).2]
    omega
  rw [e,sum_const,nsmul_eq_mul,Nat.cast_id,card_powersetCard,mul_comm]

theorem next_rank (k : ℕ) (U : Mask) :
    ∑ D ∈ endpoints (k+1) U, charge k D =
      (∑ D ∈ endpoints (k+1) U, charge (k+1) D) + (endpoints (k+1) U).card := by
  have e : ∑ D ∈ endpoints (k+1) U, charge k D =
      ∑ D ∈ endpoints (k+1) U, (charge (k+1) D + 1) := by
    refine sum_congr rfl fun D h => ?_
    have le : k+1 ≤ D.card := (mem_filter.mp h).2
    unfold charge
    omega
  rw [e,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]

theorem tail_aux (c : U.card < k+n) (e : 2*U.card ≤ 3*k) :
    ∑ D ∈ endpoints k U, charge k D ≤ 6 * U.card.choose k := by
  induction n generalizing k with
  | zero =>
    have empty : endpoints k U = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A a
      obtain ⟨s,r⟩ := mem_filter.mp a
      have l := r.trans (card_le_card (mem_powerset.mp s))
      omega
    simp [empty]
  | succ n ih =>
    have sub : endpoints k U ⊆ powersetCard k U ∪ endpoints (k+1) U := by
      intro A h
      obtain ⟨s,r⟩ := mem_filter.mp h
      rcases r.eq_or_lt with l|l
      · exact mem_union_left _ (mem_powersetCard.mpr ⟨mem_powerset.mp s,l.symm⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨s,l⟩)
    refine (sum_le_sum_of_subset (f:=charge k) sub).trans
      ((union_le (charge k) _ _).trans ?_)
    rw [one_rank,next_rank]
    have e' : 2*U.card ≤ 3*(k+1) := by omega
    have low := ih (k:=k+1) (by omega) e'
    have low' := Shell.tail_bound e'
    have drop := Shell.rank_drop e
    omega

theorem weighted (e : 2*U.card ≤ 3*k) :
    ∑ D ∈ endpoints k U, charge k D ≤ 6 * U.card.choose k :=
  tail_aux (n:=U.card+1) (by omega) e

end Fc
end
end Erdos1189.Fixed
