import Erdos1189.ErrorScale
/-! Absorb all unused capacity at once and retain the whole selected penalty. -/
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

theorem Window.rateGroups :
    3 * groupLimit k (broad k) (benchmark k) K * regularTax k ≤
      13200 * K^2 * allowanceE k := by
  have p := z.lp
  have v := z.dp
  have u := slow_ge z.l1
  have q := z.prime.1
  have h : groupLimit k (broad k) (benchmark k) K =
      2 * K * broad k * benchmark k * (1 + slow k) / log k := by unfold groupLimit; ring
  have w : 1 + slow k ≤ 2 * slow k := by linarith
  rw [h,regularTax]
  calc
    _ ≤ 3 * (2 * K * (11*sqrt k) * (K * X k) * (2 * slow k) / log k) * (100 * slow k) := by
      have := z.xp
      gcongr
      · exact z.broad_bounds.2
      · exact z.limit
    _ = _ := by
      rw [rootX,allowanceE]
      have := z.zp
      field_simp
      rw [show (sqrt k)^2 = k from sq_sqrt (Nat.cast_nonneg _),sq_sqrt p.le]
      ring

def surcharge (K : ℝ) := 130000 + 13200*K^2

theorem Window.sufficient :
    overhead k (thin k) (broad k) (weightCut k) (benchmark k)
      (regularTax k) (specialTax k) (groupLimit k (broad k) (benchmark k) K)
      ≤ surcharge K * allowanceE k := by
  have w : (k:ℝ)*(2/log k) = 2*remCost k := by unfold remCost; ring
  unfold overhead surcharge
  linarith only [w,z.rateGroups,z.letterPrice,z.payPrice,z.rebate,z.rem_le,z.rem_pos]

theorem Window.log_upper :
    log (irreducibleCount k:ℝ) ≤ J k - k*log (benchmark k) + payout (benchmark k) +
      surcharge K * allowanceE k := by
  have e := z.limit'.trans (mul_le_mul_of_nonneg_right z.broad_gt z.lp.le)
  exact (all_orders z.rules z.range z.slack
    (fun _ _ g => g.groups z.prime z.l1 z.dp z.broad_gt e)).trans
      (add_le_add le_rfl z.sufficient)

end
end Erdos1189.Refined
