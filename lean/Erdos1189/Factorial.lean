import Erdos1189.Items
/-! Elementary factorial estimates, retaining the entire linear term. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Erdos1189BBMST
variable {p t s k n j i : ℕ} {a b d : ℝ}
def stir (n : ℕ) := (n:ℝ) * (Real.log n - 1)
def logFac (n : ℕ) := Real.log (n.factorial:ℝ)

theorem logFac_pos (n : ℕ) : 0 ≤ logFac n :=
  Real.log_nonneg (by exact_mod_cast n.factorial_pos)

theorem logFac_step (n : ℕ) :
    logFac (n+1) = Real.log ((n:ℝ)+1) + logFac n := by
  have p := n.factorial_pos
  rw [logFac,logFac,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Real.log_mul (by positivity) (by positivity)]

theorem log_steps (u : 0 < (n:ℝ)) :
    (n:ℝ) * (Real.log (n+1:ℝ) - Real.log n) ≤ 1 ∧
    1 ≤ ((n:ℝ)+1) * (Real.log (n+1:ℝ) - Real.log n) := by
  rw [←Real.log_div (by positivity) u.ne']
  have f := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  have g := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
  constructor
  · refine (mul_le_mul_of_nonneg_left f u.le).trans ?_
    rw [mul_sub,mul_div_cancel₀ _ u.ne',mul_one]
    linarith
  · rw [←inv_div,Real.log_inv]
    have w := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (n:ℝ)+1)
    rw [mul_sub,mul_div_cancel₀ _ (by positivity),mul_one] at w
    linarith

theorem factorial_cost (n : ℕ) :
    stir n ≤ logFac n ∧ logFac n ≤ stir n + 1 + Real.log n := by
  induction n with
  | zero => simp [stir,logFac]
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl|u
    · norm_num [stir,logFac]
    have t := log_steps (Nat.cast_pos.mpr u)
    rw [logFac_step]
    unfold stir at *
    push_cast
    constructor <;> linarith [ih.1,ih.2,t.1,t.2]

theorem logFac_simple (u : 0 < n) :
    logFac n ≤ (n:ℝ) * Real.log n := by
  have g := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr u : (0:ℝ)<n)
  have b := (factorial_cost n).2
  unfold stir at b
  linarith

end
end Erdos1189.Refined
