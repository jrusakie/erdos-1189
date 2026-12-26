import Erdos1189.FlagCost
/-! Total supplement to the unordered code. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Incidence
open Real
variable {N k n m i j r s B C h p : ℕ} {a b d : ℝ} {A H : Finset ℕ}
    {L : List (Place N)} {P Q Y : ℕ → Finset ℕ}
local instance (priority := high) (N : ℕ) : DecidableEq (Place N) := Classical.typeDecidableEq _

def groupCost (f : ℕ → ℕ) (n : ℕ) (d : ℝ) (C : ℕ) :=
  ((band C).card:ℝ) * d + (tall f n d C).card * (C:ℝ)
def partnerCost (k : ℕ) (d : ℝ) (B C h : ℕ) :=
  (B:ℝ) * d + (d * log ((k:ℝ)+1) * B + flagCap k h * C)
def LightBudget (k B h : ℕ) (d a : ℝ) :=
  d * (flagCap k h + 2) * log k ≤ B * exp a

theorem tall_weight {f : ℕ → ℕ} (u : i ∈ tall f n d B) :
    (B:ℝ) ≤ weight (visits f i) := by
  have t := (tall_mem.mp u).2
  exact Nat.cast_le.mpr (show B ≤ f i-1 by omega)

variable (R : Reading k r B C h A L P Q Y)
include R

theorem Reading.Q_bound (v : 0 < d) :
    (total (missed L P P) L.length:ℝ) ≤
      waste k (columns L) L.length d + groupCost (columns L) L.length d C := by
  have t : ∀ i < L.length, (missed L P P i).card ≤ fee (visits (columns L) i) :=
    fun i m => (card_le_card (missed_sub _ _ _ _)).trans_eq (R.slots m)
  have f : tally (tall (columns L) L.length d C) (missed L P P) ≤
      (tall (columns L) L.length d C).card * (C:ℝ) := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun _ m => Nat.cast_le.mpr
      (R.missed_lt (mem_range.mp (tall_sub _ _ _ _ m))).le
  rw [groupCost,←add_assoc]
  exact (R.route.tally_split d C t).trans
    (add_le_add (add_le_add le_rfl (R.route.low_units v C)) f)

theorem Reading.single_budget (v : 0 < d) :
    (total (singlesTax k L Y) L.length:ℝ) ≤
      3 * (waste k (columns L) L.length d + groupCost (columns L) L.length d C) := by
  have t : ∀ i < L.length, (singlesTax k L Y i).card ≤ fee (visits (columns L) i) :=
    fun i m => (card_filter_le _ _).trans_eq (R.size_slots m)
  have f := R.route.tally_split d C t
  have w := tally_part (Y:=singlesTax k L Y) (Z:=missed L P Y) (tall_sub (columns L) L.length d C)
    (fun _ m => R.singles_tax (good_mem.mp (tall_mem.mp m).1).1 (tall_mem.mp m).2)
  have g : (total (missed L P Y) L.length:ℝ) ≤ 2 * total (missed L P P) L.length :=
    by exact_mod_cast R.twice
  have y := R.Q_bound v
  have x := R.route.low_units v C
  have o : 0 ≤ ((tall (columns L) L.length d C).card:ℝ)*C := by positivity
  unfold groupCost at *
  linarith only [f,w,g,y,x,o]

theorem Reading.eligible (v : 0 < d) (l : 0 ≤ log k) (t : 0 < B)
    (u : LightBudget k B h d a) (q : i ∈ tall (columns L) L.length d B) :
    Eligible k (marked L A h) (visits (columns L) i) a := by
  have g := R.route.admissible v (tall_mem.mp q).1
  have e := (mul_le_mul_of_nonneg_right (tall_weight q)
    (show 0 ≤ ((visits (columns L) i).2:ℝ)+1 by positivity)).trans g
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr t : (0:ℝ) < B)
  rw [←mul_assoc,←mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ l) u
  exact mul_le_mul e (add_le_add R.marked_bound le_rfl) (by positivity) v.le

theorem Reading.tail_budget (v : 0 < d) (l : 0 ≤ log k) (t : 0 < B)
    (u : LightBudget k B h d a) :
    (total (tailsTax k L (marked L A h) a Y) L.length:ℝ) ≤
      waste k (columns L) L.length d + partnerCost k d B C h := by
  have e : ∀ i < L.length, (tailsTax k L (marked L A h) a Y i).card ≤ fee (visits (columns L) i) :=
    fun i m => (card_filter_le _ _).trans_eq (R.size_slots m)
  refine (R.route.tally_split d B e).trans ?_
  rw [partnerCost,←add_assoc]
  refine add_le_add (add_le_add le_rfl ((R.route.low_units v B).trans
    (mul_le_mul_of_nonneg_right (count_band (Nat.cast_nonneg _)) v.le))) ?_
  refine le_trans ?_ (R.rough_sum (S:=tall (columns L) L.length d B) (filter_subset _ _) v)
  exact sum_le_sum fun _ m => Nat.cast_le.mpr
    (R.tails_tax (good_mem.mp (tall_mem.mp m).1).1 (R.eligible v l t u m))

end
end Erdos1189.Refined
