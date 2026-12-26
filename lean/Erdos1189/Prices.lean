import Erdos1189.Basket
/-! Limiting total cost, bounded depth weights, and the log-price moment. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
def paid (d : ℝ) (u : ℕ → ℝ) := ∑ z ∈ basket d, u z.2 * weight z
def target (u : ℕ → ℝ) := ∑' t, u t * tauTerm t^2
def paidLog (d : ℝ) := ∑ z ∈ basket d, weight z * Real.log (d * speed z)
def expense (d : ℝ) := ∑ z ∈ basket d, weight z

theorem paid_depth (v : 0 ≤ d) (u : ℕ → ℝ) :
    paid d u = ∑' t, u t * H (d*tauTerm t) := by
  rw [paid,layer_sum v]
  refine tsum_congr fun t => ?_
  rw [H,mul_sum]
  rfl

theorem log_depth (v : 0 ≤ d) : paidLog d = ∑' t, M (d*tauTerm t) := by
  rw [paidLog,layer_sum v]
  refine tsum_congr fun t => sum_congr rfl fun p _ => ?_
  rw [speed,←mul_div_assoc]
  rfl

theorem paid_limit {u : ℕ → ℝ} (f : ∀ t, 0 ≤ u t) (e : ∀ t, u t ≤ 1) (v : 0 < a) :
    Tendsto (fun k : ℕ => paid (a*X k) u / k) atTop (𝓝 (a^2 * target u)) := by
  let g (t : ℕ) := a^2 * (u t * tauTerm t^2)
  let F (k t : ℕ) := u t * H (a * X k * tauTerm t) / k
  have t0 (k : ℕ) : 0 ≤ a * X k := mul_nonneg v.le (Real.sqrt_nonneg _)
  have l (t) : Tendsto (fun k => F k t) atTop (𝓝 (g t)) := by
    have r := (H_limit (mul_pos v (tauTerm_pos t))).const_mul (u t)
    rw [show g t = u t * (a*tauTerm t)^2 by unfold g; ring]
    refine r.congr (fun k => ?_)
    dsimp [F,ratio]
    rw [←mul_div_assoc,mul_right_comm a]
  have z : Tendsto (fun k => ∑' t, F k t) atTop (𝓝 (∑' t, g t)) := by
    refine dominated v l (Eventually.of_forall fun k t => ?_)
    have b := mul_nonneg (t0 k) (tauTerm_pos t).le
    dsimp only [F]
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (f t) (H_nonneg _)) (Nat.cast_nonneg _))]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (H_nonneg _) (e t)).trans
      (H_le b)) (Nat.cast_nonneg _)
  unfold target
  rw [←tsum_mul_left]
  refine z.congr (fun k => ?_)
  dsimp only [F]
  rw [tsum_div_const,paid_depth (t0 k)]

theorem expense_limit (v : 0 < a) :
    Tendsto (fun k : ℕ => expense (a*X k) / k) atTop (𝓝 (a^2 * bbmstTau)) := by
  have z := paid_limit (u:=fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) v
  simpa only [paid,target,one_mul,expense,bbmstTau,tauTerm] using z

theorem log_limit (v : 0 < a) :
    Tendsto (fun k : ℕ => paidLog (a*X k) / k) atTop (𝓝 (a^2/2 * bbmstTau)) := by
  let g (t : ℕ) := (a^2/2) * tauTerm t^2
  let F (k t : ℕ) := M (a * X k * tauTerm t) / k
  have t0 (k : ℕ) : 0 ≤ a * X k := mul_nonneg v.le (Real.sqrt_nonneg _)
  have l (t) : Tendsto (fun k => F k t) atTop (𝓝 (g t)) := by
    have r := M_limit (mul_pos v (tauTerm_pos t))
    rw [show g t = 1/2*(a*tauTerm t)^2 by unfold g; ring]
    refine r.congr (fun k => ?_)
    dsimp [F,normM]
    rw [mul_right_comm a]
  have z : Tendsto (fun k => ∑' t, F k t) atTop (𝓝 (∑' t, g t)) := by
    refine dominated v l (Eventually.of_forall fun k t => ?_)
    have b := mul_nonneg (t0 k) (tauTerm_pos t).le
    dsimp only [F]
    rw [abs_of_nonneg (div_nonneg (M_nonneg b) (Nat.cast_nonneg _))]
    exact div_le_div_of_nonneg_right (M_le b) (Nat.cast_nonneg _)
  change Tendsto _ _ (𝓝 (a^2/2 * ∑' t, tauTerm t^2))
  rw [←tsum_mul_left]
  refine z.congr (fun k => ?_)
  dsimp only [F]
  rw [tsum_div_const,log_depth (t0 k)]

end
end Erdos1189.Refined
