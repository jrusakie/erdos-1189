import Erdos1189.FpGuard

/-! A carved interval pays for its matching queries and keeps the
budget of every surviving output zone. A nonmatching root can need
one extra query to discover that the whole interval survives. -/
namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}
variable {f : Probe}

namespace Fp

def debit (k q b : ℕ) (U : Mask) (Z : Finset Rect × ℕ) : ℕ :=
  Z.2 + ∑ B ∈ Z.1, credit k q b U B.1 B.2

private theorem combine (L H : Finset Rect × ℕ) :
    debit k q b U (L.1 ∪ H.1,3 + L.2 + H.2) ≤ 3 + debit k q b U L + debit k q b U H := by
  let w := fun B : Rect => credit k q b U B.1 B.2
  have t : ∑ B ∈ L.1 ∪ H.1, w B ≤ (∑ B ∈ L.1, w B) + ∑ B ∈ H.1, w B := by
    rw [← sum_union_inter]
    exact Nat.le_add_right _ _
  unfold debit
  dsimp only
  unfold w at t
  omega

theorem charged_pay (a : policy k q b G D) (u : strong k q b U D)
    (v : ∀ i ∈ D, 1 < i) (R : Mask) (n : ℕ) :
    debit k q b U (charged k G n R D) ≤
      credit k q b U R D + (if yes G D then 0 else 1) := by
  induction n generalizing R D with
  | zero => simp [charged,debit]
  | succ n ih =>
    have base : 3 ≤ credit k q b U R D := Nat.le_add_right ..
    rw [charged]
    split
    next t =>
      split
      next y =>
        split
        · simp only [debit,sum_empty]; omega
        next h =>
          split
          · simp only [debit,sum_empty]; omega
          dsimp only
          split
          next p =>
            let d := (evades G R D).min' p
            obtain ⟨e,r,g⟩ := pivot_valid y (min'_mem _ p)
            have right : strong k q b U (D.erase d) := strong_erase a u v y e g h
            have pay := pay_split (d:=d) t.1 e r right.implies
            have l := ih a u v (insert d R)
            have f := ih (a.subset (erase_subset ..)) right
              (fun i j => v i (mem_erase.mp j).2) R
            refine (combine _ _).trans ?_
            have z (H : Mask) : (if yes G H then 0 else 1 : ℕ) ≤ 1 := by split <;> omega
            have z₁ := z D
            have z₂ := z (D.erase d)
            change 3 + debit k q b U (charged k G n (insert d R) D) +
              debit k q b U (charged k G n R (D.erase d)) ≤ _
            omega
          · simp only [debit,sum_empty]; omega
      · simp [debit,add_comm]
    · simp [debit]

theorem zones_pay (a : policy k q b G D) (u : strong k q b U D)
    (v : ∀ i ∈ D, 1 < i) (s : G ⊆ D) (R : Mask) :
    (charged k G (D.card+1) R D).2 + ∑ B ∈ zones k G R D, credit k q b U B.1 B.2 ≤
      credit k q b U R D := by
  have h := charged_pay a u v R (D.card+1)
  rw [debit,same_zones,ite_eq_left (yes_iff.mpr (sub_leads s)),add_zero] at h
  exact h

end Fp

end
end Erdos1189.Fixed
