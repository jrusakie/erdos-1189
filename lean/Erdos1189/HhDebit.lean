import Erdos1189.HhWeight
import Erdos1189.HgWalk

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

attribute [local irreducible] gather visit Gb.select

theorem visit_fee (p : Short q b) (e : b ≤ Fixed.cutoff k) (t : FixedTest f)
    (l : 5 ≤ k) (v : ∀ i ∈ U, 1 < i) (s : D ⊆ U) (r : Good k R D) :
    (visit f k n R D).2 ≤ credit q b U D + ∑ V ∈ band R D, weight k q b U V := by
  induction n generalizing D R with
  | zero => simp [visit]
  | succ n ih =>
    let w := weight k q b U
    have low : (node f k D).2.card + 1 ≤ credit q b U D + ∑ V ∈ band R D, w V :=
      (node_weight s r f q b).trans (Nat.add_le_add_left (single_le_sum (f:=w)
        (fun _ _ => Nat.zero_le _) (mem_band.mpr ⟨r.1.1,Subset.rfl⟩)) _)
    rw [visit]
    dsimp only
    split
    · exact low
    next G z =>
      split
      · exact low
      · have d := (node_some t l (fun _ m => v _ (s m)) r.1.2.2 z).1
        simp only [pivots_eq d (fun _ m => v _ (s m)),gather_pay]
        have c : (∑ B ∈ forks k G R D, (visit f k n B.1 B.2).2) ≤
            (∑ B ∈ forks k G R D, credit q b U B.2) +
              ∑ B ∈ forks k G R D, ∑ V ∈ interior B, w V := by
          rw [← sum_add_distrib]
          exact sum_le_sum fun B m => ih ((fork_sub d m).2.1.trans s) (fork_good r.2.2 m)
        refine (Nat.add_le_add_left c _).trans ?_
        rw [←add_assoc]
        apply le_trans (Nat.add_le_add_right (extra_weight p e t l v s r z) _)
        rw [add_assoc]
        exact Nat.add_le_add_left (fork_sum r.1.1 d w k) _

def overhead (k : ℕ) (U : Mask) := 1 + k + k * (U.card + 3)

theorem trial_fee (p : Short q b) (e : b ≤ Fixed.cutoff k) (t : FixedTest f)
    (l : 5 ≤ k) (v : ∀ i ∈ U, 1 < i) (s : Hull.stockAt x ⊆ U) :
    (trial f k x).2 ≤ overhead k U + ∑ V ∈ shelf U x, weight k q b U V := by
  have pos : 0 < k := by omega
  rw [trial]
  dsimp only
  split
  · simp only [gather_pay,overhead]
    have h := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (low_card (A:=front k (Hull.stockAt x)) inter_subset_right)).trans
        (Nat.pow_log_le_self _ pos.ne')
    let T := starts k x (Hull.stockAt x)
    let w := weight k q b U
    have a : (∑ B ∈ T, (visit f k ((Hull.stockAt x).card+1) B.1 B.2).2) ≤
        (∑ _B ∈ T, (U.card + 3)) + ∑ B ∈ T, ∑ V ∈ interior B, w V := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun B m => ?_
      apply le_trans (visit_fee p e t l v ((start_sub m).2.trans s) (start_good m))
      apply Nat.add_le_add_right
      unfold credit
      split <;> omega
    rw [sum_const,smul_eq_mul] at a
    have g := a.trans (Nat.add_le_add
      (Nat.mul_le_mul_right _ (start_count x (Hull.stockAt x) pos)) (start_sum s w k))
    rw [add_assoc (1+k)]
    exact Nat.add_le_add (Nat.add_le_add_left h _) g
  · dsimp only
    unfold overhead
    omega

end Erdos1189.Sieved
