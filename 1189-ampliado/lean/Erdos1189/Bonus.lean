import Erdos1189.RefinedLower
/-! Normalize the nonfactorial part of a price by a bounded weight.
This puts the depth distribution and the log-price moment on the same footing. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}

def offset (t : ℕ) := Real.log (((t:ℝ)+1) * tauTerm t) + tauTerm t / 2
def bonus (t : ℕ) := (1 - offset t)/2

def benefit (d : ℝ) (z : Item) :=
  2 * (bonus z.2 * weight z) + weight z * Real.log (d * speed z)

def payout (d : ℝ) := ∑ z ∈ basket d, benefit d z

def rateCoef (a : ℝ) := 2 * (a^2 * target bonus) + a^2/2 * bbmstTau
def secondCoef := rateCoef root - Real.log root

theorem offset_abs (t : ℕ) : |offset t| ≤ 1 := by
  have v := tauTerm_pos t
  have u := tau_lower t
  have f : (1:ℝ)/2 ≤ ((t:ℝ)+1) * tauTerm t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left u (by positivity))
    rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have b := Real.log_le_log (by norm_num : (0:ℝ)<1/2) f
  rw [one_div,Real.log_inv] at b
  have g : Real.log (((t:ℝ)+1) * tauTerm t) ≤ 0 :=
    Real.log_nonpos (by positivity) (by rw [mul_comm]; exact tau_mul_le _)
  have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have q : tauTerm t ≤ 1 := worth_le (2,t)
  unfold offset
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem bonus_nn (t : ℕ) : 0 ≤ bonus t := by unfold bonus; linarith [(abs_le.mp (offset_abs t)).2]
theorem bonus_le (t : ℕ) : bonus t ≤ 1 := by unfold bonus; linarith [(abs_le.mp (offset_abs t)).1]

theorem benefit_nn (v : 0 < d) {z : Item} (m : z ∈ basket d) : 0 ≤ benefit d z := by
  obtain ⟨_,u⟩ := (basket_mem v).mp m
  have g : 1 ≤ d * speed z := by rw [mul_comm]; exact (div_le_iff₀ v).mp u
  have w := weight_nonneg z
  exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (bonus_nn _) w))
    (mul_nonneg w (Real.log_nonneg g))

theorem benefit_mono (v : 0 < a) (l : a ≤ b) {z : Item} (m : z ∈ basket a) :
    benefit a z ≤ benefit b z := by
  have u := speed_pos ((basket_mem v).mp m).1
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (Real.log_le_log (mul_pos v u) (mul_le_mul_of_nonneg_right l u.le)) (weight_nonneg _))

theorem normalize_penalty (v : 0 < d) {z : Item} (p : z.1.Prime) :
    penalty z = weight z * Real.log d - benefit d z := by
  have w := weight_pos p
  have g : 0 < worth z := tauTerm_pos _
  rw [penalty,entry,stir,benefit,bonus,offset,speed,Real.log_mul v.ne' (div_pos g w).ne',
    Real.log_div g.ne' w.ne',Real.log_mul (by positivity) (tauTerm_pos _).ne']
  unfold weight worth
  ring

theorem payout_limit (v : 0 < a) :
    Tendsto (fun k : ℕ => payout (a*X k) / k) atTop (𝓝 (rateCoef a)) := by
  have g := ((paid_limit bonus_nn bonus_le v).const_mul 2).add (log_limit v)
  apply g.congr
  intro k
  dsimp only [payout,paid,paidLog,benefit]
  rw [sum_add_distrib,←mul_sum,add_div,mul_div_assoc]

theorem coefficient_cont : Continuous rateCoef := by
  unfold rateCoef
  fun_prop

end
end Erdos1189.Refined
