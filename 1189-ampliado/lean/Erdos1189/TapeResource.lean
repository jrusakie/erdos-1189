import Erdos1189.TapeWidths
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}
open Erdos1189.Register

/-! Bounds use the size of the three supplied machines, not the
number of supports, periods, or words. -/

variable (W Q : Plain k) (R : Decorated k) (r : ℕ) (A : Mask)

theorem debit_width (d : u.Nodup) (l : u.toFinset = stock k x) :
    width (debit u x A R) ≤ 24*(u.length+1)*u.length*x*width R := by
  rw [debit,(widths _ _).2,(widths _ _).2,gate_width]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (width R) (tally_width d l))).trans
    (le_of_eq (by ring))

theorem first_width (d : u.Nodup) (l : u.toFinset = stock k x) :
    width (firstTest u x A R) ≤ 48*(u.length+1)*u.length*x*width R := by
  unfold firstTest
  rw [(widths _ _).1]
  have v := debit_width R A d l
  exact (Nat.add_le_add v v).trans (le_of_eq (by ring))

theorem second_width (d : u.Nodup) (l : u.toFinset = stock k x) :
    width (secondTest u r x A W Q R) ≤ width W + 24*(u.length+1)*u.length*x*width R +
      (k*x+(u.length+1))*width Q + 2 := by
  rw [secondTest,(widths _ _).1,(widths _ _).1,(widths _ _).1,(widths _ _).2,
    lifted,fold_width,cost,fold_width]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (debit_width R A d l) _)
    (Nat.mul_le_mul_right _ (faults_width l))) (le_of_eq (screen_width (K:=FieldAt k) (fun _ n : ℕ => n = 0)))

theorem letters_bound (l : u.toFinset = stock k x) (m : i ∈ u) :
    (alphabet r i).card ≤ (r+2)*((x+1)*x) := by
  rw [alphabet,card_product,card_product,power,token,digit,card_range,card_range,card_range]
  have v := (mem_Icc.mp (mem_filter.mp
    (show i ∈ stock k x from l ▸ List.mem_toFinset.mpr m)).1).2
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.succ_le_succ v) v)

end
end Erdos1189.Tape
