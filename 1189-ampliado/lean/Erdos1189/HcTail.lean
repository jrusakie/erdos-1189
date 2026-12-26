import Erdos1189.HcDown
import Erdos1189.FcTail

/-! The two tail bounds use the same split at the lowest rank.
At every higher rank lowering the threshold by one charges exactly
one more unit per surviving set. -/
namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

variable {U : Mask} {k j n : ℕ}

namespace Hc

theorem half (r : Room U k) (p : 0 < k) (s : 4*(U.card-k) ≤ k) (t : k ≤ j) :
    2 * (level U (j+1)).card ≤ (level U j).card := by
  apply Nat.le_of_mul_le_mul_left _ p
  rw [mul_left_comm k 2]
  refine (Nat.mul_le_mul_left 2 (down r t)).trans ?_
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem split (U : Mask) (j : ℕ) :
    layers U j ⊆ level U j ∪ layers U (j+1) := by
  intro D h
  obtain ⟨sub,le,valid⟩ := mem_layers.mp h
  rcases le.eq_or_lt with e|e
  · exact mem_union_left _ (mem_level.mpr ⟨sub,e.symm,valid⟩)
  exact mem_union_right _ (mem_layers.mpr ⟨sub,e,valid⟩)

theorem base_fee (U : Mask) (j : ℕ) :
    ∑ D ∈ level U j, Fixed.Fc.charge j D = 2 * (level U j).card := by
  have eq : ∑ D ∈ level U j, Fixed.Fc.charge j D = ∑ _D ∈ level U j, 2 := by
    refine sum_congr rfl fun D h => ?_
    rw [Fixed.Fc.charge,(mem_level.mp h).2.1]
    omega
  rw [eq,sum_const,smul_eq_mul,mul_comm]

theorem extra_fee (U : Mask) (j : ℕ) :
    ∑ D ∈ layers U (j+1), Fixed.Fc.charge j D =
      (∑ D ∈ layers U (j+1), Fixed.Fc.charge (j+1) D) + (layers U (j+1)).card := by
  have eq : ∑ D ∈ layers U (j+1), Fixed.Fc.charge j D =
      ∑ D ∈ layers U (j+1), (Fixed.Fc.charge (j+1) D + 1) := by
    refine sum_congr rfl fun D h => ?_
    have le := (mem_layers.mp h).2.1
    unfold Fixed.Fc.charge
    omega
  rw [eq,sum_add_distrib,sum_const,smul_eq_mul,mul_one]

theorem totals (r : Room U k) (p : 0 < k) (s : 4*(U.card-k) ≤ k) (t : k ≤ j)
    (u : U.card < j+n) :
    (layers U j).card ≤ 2 * (level U j).card ∧
    (∑ D ∈ layers U j, Fixed.Fc.charge j D) ≤ 6 * (level U j).card := by
  induction n generalizing j with
  | zero =>
    have empty : layers U j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro D h
      obtain ⟨sub,le,_⟩ := mem_layers.mp h
      have l := le.trans (card_le_card sub)
      omega
    simp [empty]
  | succ n ih =>
    obtain ⟨sz,pay⟩ := ih (j:=j+1) (by omega) (by omega)
    have drop := half r p s t
    have parts := split U j
    constructor
    · have h := (card_le_card parts).trans (card_union_le _ _)
      omega
    refine (sum_le_sum_of_subset (f:=Fixed.Fc.charge j) parts).trans
      ((Fixed.Fc.union_le (Fixed.Fc.charge j) _ _).trans ?_)
    rw [base_fee,extra_fee]
    omega

end Hc

theorem layers_size (r : Room U k) (p : 0 < k) (s : 4*(U.card-k) ≤ k) (t : k ≤ j) :
    (layers U j).card ≤ 2 * (level U j).card :=
  (Hc.totals (n:=U.card+1) r p s t (by omega)).1

theorem layers_pay (r : Room U k) (p : 0 < k) (s : 4*(U.card-k) ≤ k) (t : k ≤ j) :
    (∑ D ∈ layers U j, Fixed.Fc.charge j D) ≤ 6 * (level U j).card :=
  (Hc.totals (n:=U.card+1) r p s t (by omega)).2

end Erdos1189.Sieved
