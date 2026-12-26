import Erdos1189.WindowsLog
/-! Ceilings and floors for the four tiers. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
open Real
variable {B C h r : ℕ} {K : ℝ} {f : ℕ → ℕ}
variable (z : Window K k)
include z

theorem Window.arity_bounds : 10*log k ≤ arity k ∧ (arity k:ℝ) ≤ 11*log k := by
  have t := z.lp
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith [z.l1])⟩

theorem Window.thin_bounds :
    sqrt k / log k ^ 5 ≤ thin k ∧ (thin k:ℝ) ≤ 2*(sqrt k / log k ^ 5) := by
  have t := z.lp
  have u : 1 ≤ sqrt k / log k ^ 5 := (one_le_div (by positivity)).mpr (z.fits (by decide))
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩

theorem Window.broad_bounds : 10*sqrt k ≤ broad k ∧ (broad k:ℝ) ≤ 11*sqrt k := by
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith [z.y1])⟩

theorem Window.weight_bound : (weightCut k:ℝ) ≤ (k:ℝ) / log k ^ 12 := by
  have := z.lp
  exact Nat.floor_le (by positivity)

theorem Window.flags_bound : flagCap k (weightCut k) ≤ 2 * log k ^ 12 := by
  have u : (k:ℝ) / log k ^ 12 < (weightCut k:ℝ)+1 := Nat.lt_floor_add_one _
  have := z.lp
  rw [div_lt_iff₀ (by positivity)] at u
  rw [flagCap,div_le_iff₀ (by positivity)]
  linarith only [u]

theorem Window.many : 2 ≤ arity k ∧ 2 ≤ thin k ∧ thin k ≤ broad k := by
  have l := z.lp
  have u := z.thin_bounds
  have r : 2 ≤ sqrt k / log k ^ 5 := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith [z.long] : 2 ≤ log k)
      (by positivity)) (by rw [←pow_succ']; exact z.fits (by decide))
  have g : (thin k:ℝ) ≤ broad k :=
    u.2.trans ((mul_le_mul_of_nonneg_left
      (div_le_self (sqrt_nonneg _) (one_le_pow₀ z.l1)) (by norm_num)).trans
        ((by linarith [z.yp] : 2*sqrt k ≤ 10*sqrt k).trans z.broad_bounds.1))
  have o : 2 ≤ (arity k:ℝ) := by linarith [z.arity_bounds.1,z.long]
  exact ⟨by exact_mod_cast o,by exact_mod_cast r.trans u.1,by exact_mod_cast g⟩

theorem Window.broad_gt : sqrt k ≤ broad k :=
  (by linarith [z.yp] : sqrt k ≤ 10*sqrt k).trans z.broad_bounds.1

end
end Erdos1189.Refined
