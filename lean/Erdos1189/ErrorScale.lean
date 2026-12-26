import Erdos1189.PricedRules
/-! Error budget on the scale k/log k for headings, long tails
and logarithms times powers of the reciprocal marginal efficiency. -/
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

def remCost (k : ℕ) := (k:ℝ) / log k

theorem Window.rem_pos : 0 < remCost k := div_pos (Nat.cast_pos.mpr z.pos) z.lp
theorem Window.E_pos : 0 < allowanceE k := by
  have t := z.pos
  have y := z.zp
  have s := slow_ge z.l1
  unfold allowanceE
  positivity

theorem Window.rem_le : remCost k ≤ allowanceE k :=
  (div_le_div_of_nonneg_left (Nat.cast_nonneg _) z.zp z.flat).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_pow₀ (slow_ge z.l1))) z.zp.le)

theorem Window.room_rem {n : ℕ} (u : n ≤ 39) :
    sqrt k * log k ^ n ≤ remCost k := by
  rw [remCost,le_div_iff₀ z.lp,mul_assoc,←pow_succ]
  exact (mul_le_mul_of_nonneg_left (z.fits (by omega)) z.yp.le).trans_eq
    ((sq _).symm.trans (sq_sqrt (Nat.cast_nonneg _)))

theorem Window.bench_rem {n : ℕ} (u : n ≤ 38) :
    benchmark k * log k ^ n ≤ remCost k := by
  have l := z.lp
  exact (mul_le_mul_of_nonneg_right z.limit' (by positivity : 0 ≤ log k ^ n)).trans (by
    rw [mul_assoc,←pow_succ']; exact z.room_rem (by omega))

theorem Window.radius_rem {n : ℕ} (u : n ≤ 38) :
    radius k * log k ^ n ≤ remCost k := by
  have l := z.lp
  exact (mul_le_mul_of_nonneg_right z.next.le (by positivity)).trans (z.bench_rem u)

theorem Window.small_log : log k ≤ remCost k := by
  have w := z.room_rem (n:=1) (by decide)
  rw [pow_one] at w
  exact (le_mul_of_one_le_left z.lp.le z.y1).trans w

theorem Window.letterPrice :
    headerLoss k (benchmark k) ≤ 18*remCost k := by
  have t := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_later' z.pos z.l1) z.dp.le) z.lp.le
  unfold headerLoss
  linarith only [t,z.small_log,z.bench_rem (n:=2) (by decide)]

theorem Window.payPrice :
    partnerCost k (benchmark k) (thin k) (broad k) (weightCut k) * specialTax k ≤
      2800 * remCost k := by
  have l := z.lp
  have t : thin k * benchmark k * log k ^ 3 ≤ 2 * remCost k := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul z.thin_bounds.2 z.limit'
      z.dp.le (by positivity)) (by positivity)) ?_
    unfold remCost
    field_simp
    rw [sq_sqrt (Nat.cast_nonneg _)]
  have g : benchmark k * log (k+1:ℝ) * thin k * log k ^ 2 ≤ 4 * remCost k := by
    have u := mul_le_mul_of_nonneg_right (log_later' z.pos z.l1)
      (by have := z.dp; positivity : 0 ≤ benchmark k * thin k * log k ^ 2)
    linarith only [u,t]
  have y : flagCap k (weightCut k) * broad k * log k ^ 2 ≤ 22 * remCost k := by
    have u := mul_le_mul_of_nonneg_right
      (mul_le_mul z.flags_bound z.broad_bounds.2 (Nat.cast_nonneg _) (by positivity))
      (show 0 ≤ log k ^ 2 by positivity)
    linarith only [u,z.room_rem (n:=14) (by decide)]
  have e := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ z.l1 (by decide : 2 ≤ 3)) (mul_nonneg (Nat.cast_nonneg (thin k)) z.dp.le)
  unfold partnerCost specialTax
  linarith only [e,t,g,y]


theorem Window.rate_eq :
    price k - 1 / benchmark k = 1 / (benchmark k * log k ^ 3) := by
  have t := z.lp
  have p := radius_pos z.pos
  rw [←rev_radius,benchmark]
  field_simp
  ring

theorem Window.slack : 1 / benchmark k < price k := by
  have := z.lp
  have := z.dp
  exact sub_pos.mp (by rw [z.rate_eq]; positivity)

theorem Window.rebate : (debitRate k (benchmark k) (regularTax k) (specialTax k))^2 /
    (2*(price k - 1 / benchmark k)) ≤ 125000 * remCost k := by
  have w := z.lp
  have t := z.dp
  have s := slow_ge z.l1
  have u := slow_le z.l1
  have m := log_nonneg ((radius_one z.pos).trans z.next.le)
  have f := log_le_log t z.dk
  let G := debitRate k (benchmark k) (regularTax k) (specialTax k)
  have g : 0 ≤ G := by unfold G debitRate regularTax specialTax; positivity
  have h : G ≤ 500 * log k ^ 2 := by
    unfold G debitRate regularTax specialTax
    nlinarith only [z.l1,f,u]
  rw [z.rate_eq]
  refine le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ g h 2) (by positivity)) ?_
  calc _ = 125000 * (benchmark k * log k ^ 7) := by field_simp; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (z.bench_rem (by decide)) (by norm_num)

end
end Erdos1189.Refined
