import Erdos1189.LrDivide

/-! Reject both short sides before starting the continuation, but
retain the visit for the leaf at which the test is made. -/
namespace Erdos1189.Sieved.Meter.Route
open Finset Grid Fixed
open scoped Classical

def roles (k : ℕ) (D : Mask) (i : Piece) (pay : Mask → Tally) : Tally :=
  let B := block k D i
  divide (fun P => if threshold k ≤ P.card ∧ threshold k ≤ (B \ P).card
    then pay P else (∅,0)) (B.sort (· ≤ ·)) ∅

theorem roles_votes (k : ℕ) (D : Mask) (i : Piece) (pay : Mask → Tally) :
    (roles k D i pay).1 = Gc.roles k D i (fun P => (pay P).1) := by
  simp only [roles,Gc.roles,divide_votes,apply_ite Prod.fst]

theorem roles_count (k : ℕ) (D : Mask) (i : Piece) (pay : Mask → Tally) :
    (roles k D i pay).2 + 1 =
      2 * 2^(block k D i).card + ∑ P ∈ parts k D i, (pay P).2 := by
  simp only [roles,divide_count _ _ _ (sort_nodup _ _),length_sort,sort_toFinset,empty_union,
    parts,sum_filter,apply_ite Prod.snd]

theorem roles_cost (k : ℕ) (D : Mask) (i : Piece) (pay : Mask → Tally) :
    (roles k D i pay).2 ≤
      2 * 2^D.card + ∑ P ∈ parts k D i, (pay P).2 := by
  have cap : (block k D i).card ≤ D.card := card_filter_le _ _
  exact ((Nat.le_succ _).trans_eq (roles_count k D i pay)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) cap)) _)

end Erdos1189.Sieved.Meter.Route
