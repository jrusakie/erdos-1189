import Erdos1189.FbCenter
import Erdos1189.FbFork

/-! A uniform saving for both types of visits on every list, including
short lists. Index pairs with empty batches may also be charged once. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical

private theorem scale_to_factorial {k c : ℕ} (hk : 5 ≤ k)
    (hc : Real.exp 1 ≤ (c : ℝ)) :
    3 * (2^(24*k) * (4*k)^edge k) ≤ (2^95 * 4 * c)^k * k.factorial := by
  have t : 3 ≤ 2^k := (by decide : 3 ≤ 2^2).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 2^k * (2^(24*k) * (2^(70*k) * (4*k)^k)) :=
      Nat.mul_le_mul t (Nat.mul_le_mul_left _ (edge_pow hk))
    _ = (2^95)^k * (4^k * k^k) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_mul,
        show k + 24*k + 70*k = 95*k by omega, mul_pow]
    _ ≤ (2^95)^k * (4^k * (c^k * k.factorial)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_factorial hc k))
    _ = _ := by simp only [mul_pow, mul_assoc]

theorem visits_with_indices {k y c : ℕ} {D : Mask} (hc : Real.exp 1 ≤ (c : ℝ))
    (hk : 5 ≤ k) (hy : 2 ≤ y) (hl : 1 ≤ Real.log (y : ℝ)) (hw : y^66 ≤ width k)
    (sub : D ⊆ Icc 1 (4*k)) (size : D.card ≤ edge k) :
    ((centerKeys k D).card * (errors k D).card + (centerVisits k D + forkVisits k D)) *
      y^(k/16) ≤ (2^95 * 4 * c)^k * k.factorial := by
  obtain ⟨big, yw⟩ := wide_of_power hy hw
  have u := cut_saving big (show k ≤ 4*k by omega) (by omega) (by omega) yw
  have te : threshold k ≤ edge k := (limit_threshold (by omega : 0 < k)).trans
    (Nat.le_add_right ..)
  have a := Nat.mul_le_mul (center_patterns hk big sub)
    (u.trans (Nat.pow_le_pow_right (by omega : 0 < 4*k) te))
  have b := center_saving hk hy hl hw sub size
  have f := fork_saving hk hy hw sub size
  rw [add_mul,add_mul]
  exact (Nat.add_le_add a (Nat.add_le_add b f)).trans
    (le_trans (by omega) (scale_to_factorial hk hc))

theorem visits_saving :
    ∃ B : ℕ, ∀ k : ℕ, 5 ≤ k → ∀ y : ℕ, 2 ≤ y → 1 ≤ Real.log (y : ℝ) →
      y^66 ≤ Grid.width k → ∀ D : Grid.Mask, D ⊆ Icc 1 (4*k) → D.card ≤ edge k →
      (centerVisits k D + forkVisits k D) * y^(k/16) ≤ B^k * k.factorial := by
  obtain ⟨c, hc⟩ := exists_nat_gt (Real.exp 1)
  refine ⟨2^95 * 4 * c, ?_⟩
  intro k hk y hy hl hw D sub size
  exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans
    (visits_with_indices hc.le hk hy hl hw sub size)

end Erdos1189.Fixed
