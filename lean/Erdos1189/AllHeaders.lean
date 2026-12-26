import Erdos1189.TotalTax
import Erdos1189.Maximum
/-! Combining the finite code bounds. In particular no near-optimality
of the observed order will enter as a hypothesis. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Incidence
open Real
variable {N k n m i j r s B C h p : ℕ} {a b d : ℝ} {A H : Finset ℕ}
    {L : List (Place N)} {P Q Y : ℕ → Finset ℕ}
local instance (priority := high) (N : ℕ) : DecidableEq (Place N) := Classical.typeDecidableEq _

structure Rules (k r B C h : ℕ) (d a b : ℝ) : Prop where
  cuts : Scales k r B B C h
  pos : 0 < d
  log : 1 ≤ Real.log k
  basic : 0 ≤ a
  premium : 0 ≤ b
  slim : LightBudget k B h d a
  broad : ExtraBudget k r b

variable {u t : ℝ}

theorem finite_count (w : Rules k r B C h d a b) (p : 5 ≤ k)
    (j : ∀ f n, Route k f n → ledger k f n + headline k n +
       (3 * (waste k f n d + groupCost f n d C) * a +
        (waste k f n d + partnerCost k d B C h) * b) ≤ u) :
    log (irreducibleCount k:ℝ) ≤ u := by
  obtain ⟨M,q⟩ := (admissible_size k).mpr p
  have e : 0 < (catalogue k (bound k)).card := card_pos.mpr ⟨M,mem_full.mpr q⟩
  rw [exact_count,count,countTo]
  have l := zero_lt_one.trans_le w.log
  apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr e)).mpr
  apply decide_length l w.basic w.broad
  intro A g
  obtain ⟨o,x⟩ := mem_full.mp g
  obtain ⟨L,P,Q,Y,R⟩ := reading_exists w.cuts o x
  refine ⟨L.length,columns L,marked L A h,R.route,columns_padded L,R.marked_mem,
    R.encode (le_trans (by decide : 1 ≤ 2) w.cuts.1) ?_⟩
  have b₀ : 0 < B := lt_of_lt_of_le (by decide) w.cuts.2.1
  refine (taxes_le _ _ _ _ _ w.premium Y).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (R.single_budget w.pos) w.basic)
    (mul_le_mul_of_nonneg_right (R.tail_budget w.pos l.le b₀ w.slim) w.premium)) ?_
  linarith only [j _ _ R.route]

def headerLoss (k : ℕ) (d : ℝ) := (1 + d * log ((k:ℝ)+1)) * (6 * log k)
def debitRate (k : ℕ) (d a b : ℝ) := 1 + log d + 6*log k + 3*a + b

theorem header_le (p : 0 < k) (v : 1 ≤ log k) (n : ℕ) :
    headline k n ≤ (1+(n:ℝ)) * (6*log k) := by
  have t := log_later' p v
  have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have f := log_le_log (by positivity) (show (k:ℝ)+2 ≤ 2*(k+1:ℝ) by linarith)
  rw [log_mul (by norm_num) (by positivity)] at f
  have g : log ((k:ℝ)+2) + log 2 ≤ 6*log k := by linarith
  unfold headline
  linarith only [t,v,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg n)]

theorem Route.header {f : ℕ → ℕ} (g : Route k f n) (p : 0 < k)
    (v : 0 < d) (l : 1 ≤ log k) :
    headline k n ≤ headerLoss k d + waste k f n d * (6 * log k) := by
  refine (header_le p l n).trans ?_
  rw [headerLoss,←add_mul,add_assoc]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (g.guests v)) (by linarith)

theorem absorb {x y z : ℝ} (p : 0 < z) :
    x*y - z*x^2/2 ≤ y^2/(2*z) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (z*x-y)]


def overhead (k B C h : ℕ) (d a b t : ℝ) :=
  k*(2/log k) + headerLoss k d + 3*t*a + partnerCost k d B C h*b +
    (debitRate k d a b)^2 / (2*(price k - 1/d))

theorem all_orders (w : Rules k r B C h d a b) (p : 5 ≤ k)
    (e : 1/d < price k) (s : ∀ f n, Route k f n → groupCost f n d C ≤ t) :
    log (irreducibleCount k:ℝ) ≤
      J k - k*log d + payout d + overhead k B C h d a b t := by
  apply finite_count w p
  intro f n g
  have v : 0 < k := by omega
  have y := absorb (x:=waste k f n d) (y:=debitRate k d a b) (sub_pos.mpr e)
  unfold overhead debitRate at *
  linarith only [y,g.overall v w.pos,g.header v w.pos w.log,
    mul_le_mul_of_nonneg_right (s _ _ g) w.basic]

end
end Erdos1189.Refined
