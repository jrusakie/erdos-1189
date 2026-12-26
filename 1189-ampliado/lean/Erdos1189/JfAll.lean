import Erdos1189.JfMiss

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

namespace Pruned
open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

attribute [local irreducible] travel gather2 go runAt trial

theorem run_miss (t : FixedTest f) (l : 5 ≤ k) (s : Hull.stockAt x ⊆ U) :
    (runAt f k x).2 ≤ overhead k U + ∑ V ∈ shelf U x, toll k U V := by
  have pos : 0 < k := by omega
  simp only [runAt]
  split
  · simp only [gather2_count]
    let T := starts k x (Hull.stockAt x)
    have a : (∑ B ∈ T, (travel f k ((Hull.stockAt x).card+1) B.1 B.2).2) ≤
        (∑ _B ∈ T, 1) + ∑ B ∈ T, ∑ V ∈ interior B, toll k U V := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun B m => ?_
      have v : ∀ i ∈ B.2, 1 < i := fun i y => Hull.valid _ i ((start_sub m).2 y)
      exact (travel_miss t l v ((start_sub m).2.trans s) (start_good m)).trans
        (Nat.add_le_add_right (single t v k) _)
    rw [sum_const,smul_eq_mul,mul_one] at a
    refine a.trans (Nat.add_le_add ((start_count x (Hull.stockAt x) pos).trans ?_)
      (start_sum s (toll k U) k))
    unfold overhead
    omega
  · exact Nat.zero_le _

theorem go_miss (t : FixedTest f) (l : 5 ≤ k) (a : m ∈ largestModulus k)
    (s : x ≤ m) (h : U = Hull.stockAt m) :
    (go f k n x).2 ≤ (m+1-x)*overhead k U + ∑ V ∈ above U x, toll k U V := by
  induction n generalizing x with
  | zero => simp [go]
  | succ n ih =>
    have d := shelf_sum U (toll k U) x
    have v := run_miss t l (x:=x) (U:=U) (by rw [h]; exact pool_mono s)
    rw [go,show m+1-x = (m-x)+1 by omega,add_mul,one_mul]
    dsimp only
    split
    next z =>
      have lt : x < m := s.lt_of_ne (by
        rintro rfl
        exact trial_full t l a ((run_le t l).1.symm.trans z))
      have g := ih (x:=x+1) lt
      rw [Nat.add_sub_add_right] at g
      dsimp only
      omega
    · dsimp only
      omega

theorem total_miss (t : FixedTest f) (l : 5 ≤ k) (a : m ∈ largestModulus k)
    (h : U = Hull.stockAt m) (n : ℕ) :
    (go f k n 1).2 ≤ m * overhead k U + (U.card + 3)^2 * (layers U (Fixed.edge k)).card := by
  have g := go_miss (n:=n) t l a (show 1 ≤ m from le_trans (by omega) (size_lower a)) h
  rw [Nat.add_sub_cancel] at g
  have s : U.powerset.filter (· ∈ layers U (Fixed.edge k)) = layers U (Fixed.edge k) := by
    ext D
    exact mem_filter.trans (and_iff_right_of_imp fun h => mem_powerset.mpr (mem_layers.mp h).1)
  have e : ∑ V ∈ U.powerset, toll k U V = (U.card+3)^2 * (layers U (Fixed.edge k)).card := by
    simp only [toll,← sum_filter,s,sum_const,smul_eq_mul]
    rw [mul_comm]
  rw [← e]
  exact g.trans (Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _)

end Pruned

end Erdos1189.Sieved
