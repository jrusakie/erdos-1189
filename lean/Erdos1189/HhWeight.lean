import Erdos1189.JaPivots
import Erdos1189.HhSum
import Erdos1189.HeLift
import Erdos1189.FdStrong

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

/-! The budget is indexed by stable supersets solely in the
analysis. An interval missing fewer than q small labels can only
have children while its upper list is wide. -/

noncomputable section

def weight (k q b : ℕ) (U D : Mask) :=
  (if D ∈ charged k q b U then 2 * Fc.charge k D else 0) +
  (if D ∈ layers U (Fixed.edge k) then (U.card + 3)^2 else 0)

def credit (q b : ℕ) (U D : Mask) :=
  if (Icc 2 b \ D).card < q then U.card + 3 else 0

theorem node_weight (s : D ⊆ U) (v : Good k R D) (f : Probe) (q b : ℕ) :
    (node f k D).2.card + 1 ≤ credit q b U D + weight k q b U D := by
  have a := node_size f k D v.1.2.2
  have r := card_le_card s
  have h := v.1.2.2
  unfold credit weight
  split
  · omega
  next y =>
    have i : D ∈ charged k q b U :=
      mem_filter.mpr ⟨mem_layers.mpr ⟨s,h,v.2.1⟩,not_lt.mp y⟩
    rw [ite_eq_left i,Fc.charge]
    omega

theorem extra_weight (p : Short q b) (e : b ≤ Fixed.cutoff k) (t : FixedTest f)
    (l : 5 ≤ k) (v : ∀ i ∈ U, 1 < i) (s : D ⊆ U) (r : Good k R D)
    (z : (node f k D).1 = some G) :
    (node f k D).2.card + 1 + ((pivots k G R D).card - (forks k G R D).card) +
      ∑ B ∈ forks k G R D, credit q b U B.2 ≤
      credit q b U D + weight k q b U D := by
  have d := (node_some t l (fun _ m => v _ (s m)) r.1.2.2 z).1
  have slack := pivots_bound d r (fun _ m => v _ (s m))
  by_cases a : Fixed.edge k < D.card
  · have m : D ∈ layers U (Fixed.edge k) := mem_layers.mpr ⟨s,a.le,r.2.1⟩
    have pay : (∑ B ∈ forks k G R D, credit q b U B.2) ≤ U.card * (U.card + 3) := by
      refine le_trans (sum_le_sum (g:=fun _ => U.card+3) ?_) ?_
      · intro B _
        unfold credit
        split <;> omega
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((fork_count d).trans (card_le_card s))
    unfold weight
    rw [ite_eq_left m]
    have b := node_size f k D r.1.2.2
    have h := card_le_card s
    have t : 2*U.card+3+U.card*(U.card+3) ≤ (U.card+3)^2 := by nlinarith
    omega
  have zero : ∑ B ∈ forks k G R D, credit q b U B.2 = 0 := by
    refine sum_eq_zero fun B y => ?_
    unfold credit
    split
    next u =>
      have h := (fork_sub d y).2.1
      have g := small_step p e t (fun _ m => v _ (s m)) r.1.2.2 (not_lt.mp a)
        (lt_of_le_of_lt (card_le_card (sdiff_subset_sdiff Subset.rfl h)) u) z
      obtain ⟨_,_,i,w,_⟩ := mem_forks.mp y
      obtain ⟨b,c⟩ := mem_sdiff.mp w
      exact (c (r.2.2 (g ▸ b))).elim
    · rfl
  rw [zero,add_zero]
  by_cases test : (Icc 2 b \ D).card < q
  · have g := small_step p e t (fun _ m => v _ (s m)) r.1.2.2 (not_lt.mp a) test z
    have pe : pivots k G R D = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i y
      obtain ⟨m,n⟩ := mem_sdiff.mp (Ja.mem_pivots.mp y).2.1
      exact n (r.2.2 (g ▸ m))
    rw [pe,card_empty,Nat.zero_sub,add_zero]
    exact node_weight s r f q b
  · have i : D ∈ charged k q b U :=
      mem_filter.mpr ⟨mem_layers.mpr ⟨s,r.1.2.2,r.2.1⟩,not_lt.mp test⟩
    rw [weight,ite_eq_left i,Fc.charge]
    have b := node_size f k D r.1.2.2
    have h := r.1.2.2
    omega

end

end Erdos1189.Sieved
