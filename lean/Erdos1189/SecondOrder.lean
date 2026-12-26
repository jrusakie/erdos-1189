import Erdos1189.ResidualLimit
/-! The exact coefficient of k in the expansion relative to J. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
open Real 
variable {B C h r : ℕ} {K : ℝ} {f : ℕ → ℕ}

def term (t : ℕ) :=
  tauTerm t ^ 2 * log (tauTerm t * sqrt (((t:ℝ)+1)*(t+2)))

def correction := 3/2 + log bbmstTau / 2 - (∑' t, term t) / bbmstTau

theorem term_eq (t : ℕ) : term t = tauTerm t^2 - 2*(bonus t * tauTerm t^2) := by
  have x := tauTerm_pos t
  have g : log (tauTerm t * sqrt (((t:ℝ)+1)*(t+2))) = offset t := by
    rw [log_mul x.ne' (by positivity),log_sqrt (by positivity),
      log_mul (by positivity) (by positivity),offset,log_mul (by positivity) x.ne']
    have o : tauTerm t = log ((t:ℝ)+2) - log ((t:ℝ)+1) := log_div (by positivity) (by positivity)
    linarith only [o]
  rw [term,g,bonus]
  ring

theorem summable_bonus : Summable (fun t => bonus t * tauTerm t^2) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (bonus_nn _) (sq_nonneg _))
    (fun _ => mul_le_of_le_one_left (sq_nonneg _) (bonus_le _)) bbmstTau_summable

theorem term_summable : Summable term :=
  (bbmstTau_summable.sub (summable_bonus.mul_left 2)).congr (fun t => (term_eq t).symm)

theorem term_sum : (∑' t, term t) = bbmstTau - 2 * target bonus := by
  rw [tsum_congr term_eq,bbmstTau_summable.tsum_sub (summable_bonus.mul_left 2),tsum_mul_left]
  rfl

theorem coefficient_exact : secondCoef = correction := by
  have u := bbmstTau_pos
  have e : root^2 = 1 / bbmstTau := (eq_div_iff u.ne').mpr root_eq
  have g : log root = -(log bbmstTau / 2) := by
    rw [root,one_div,log_inv,log_sqrt u.le]
  rw [secondCoef,rateCoef,correction,g,e,term_sum]
  field_simp
  ring

theorem second_order :
    Tendsto (fun k : ℕ =>
      (log (irreducibleCount k : ℝ) - J k + (k:ℝ)/2*log ((k:ℝ)*log k)) / k)
      atTop (𝓝 correction) := by
  rw [←coefficient_exact]
  refine residual_limit.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with k h
  have l := log_pos (by exact_mod_cast h : (1:ℝ)<k)
  rw [residual,X,Real.log_sqrt (by positivity)]
  ring

end
end Erdos1189.Refined
