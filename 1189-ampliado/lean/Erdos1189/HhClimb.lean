import Erdos1189.HhDebit

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

attribute [local irreducible] visit trial climb

theorem climb_fee (p : Short q b) (e : b ≤ Fixed.cutoff k) (t : FixedTest f)
    (l : 5 ≤ k) (a : m ∈ largestModulus k) (s : x ≤ m) (h : U = Hull.stockAt m) :
    (climb f k n x).2 ≤ (m+1-x)*overhead k U + ∑ V ∈ above U x, weight k q b U V := by
  induction n generalizing x with
  | zero => simp [climb]
  | succ n ih =>
    have d := shelf_sum U (weight k q b U) x
    have v := trial_fee p e t l (U:=U) (by rw [h]; exact Hull.valid _)
      (x:=x) (by rw [h]; exact pool_mono s)
    rw [climb, show m+1-x = (m-x)+1 by omega,add_mul,one_mul]
    dsimp only
    split
    next z =>
      have lt : x < m := s.lt_of_ne (by rintro rfl; exact trial_full t l a z)
      have g := ih (x:=x+1) lt
      rw [Nat.add_sub_add_right] at g
      dsimp only
      omega
    · dsimp only
      omega

theorem weight_sum (U : Mask) (k q b : ℕ) :
    ∑ V ∈ U.powerset, weight k q b U V =
      2 * (∑ V ∈ charged k q b U, Fc.charge k V) +
        (U.card + 3)^2 * (layers U (Fixed.edge k)).card := by
  have r : U.powerset.filter (· ∈ charged k q b U) = charged k q b U := by
    ext D
    exact mem_filter.trans (and_iff_right_of_imp fun h =>
      mem_powerset.mpr (mem_layers.mp (mem_filter.mp h).1).1)
  have s : U.powerset.filter (· ∈ layers U (Fixed.edge k)) = layers U (Fixed.edge k) := by
    ext D
    exact mem_filter.trans (and_iff_right_of_imp fun h => mem_powerset.mpr (mem_layers.mp h).1)
  simp only [weight,sum_add_distrib,← sum_filter,r,s,← mul_sum,sum_const,smul_eq_mul]
  rw [mul_comm ((U.card + 3)^2)]

theorem volume_cost (p : Short q b) (e : b ≤ Fixed.cutoff k) (t : FixedTest f)
    (l : 5 ≤ k) (a : m ∈ largestModulus k) (h : U = Hull.stockAt m) (n : ℕ) :
    (climb f k n 1).2 ≤ m*overhead k U +
      (2 * (∑ V ∈ charged k q b U, Fc.charge k V) +
        (U.card + 3)^2 * (layers U (Fixed.edge k)).card) := by
  have g := climb_fee (n:=n) p e t l a (show 1 ≤ m from le_trans (by omega) (size_lower a)) h
  rw [Nat.add_sub_cancel] at g
  rw [← weight_sum]
  exact g.trans (Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _)

end Erdos1189.Sieved
