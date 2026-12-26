import Erdos1189.DmMesh

namespace Erdos1189.Dense.GridMass
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b d i j k m n p q x B D K : ℕ} {u v w : BandSet}

/-! With D = 9^s B and K = 3s the two tails tend to zero uniformly
in B sufficiently large for each fixed s. -/

theorem log_two_small : log 2 ≤ 5/6 := by
  have t := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)
  have f := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
  rw [←show (4/3:ℝ)*(3/2) = 2 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith

theorem log_nine : log 9 ≤ 8/3 := by
  have y := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
  rw [log_div (by norm_num) (by norm_num)] at y
  rw [←show (3:ℝ)^2 = 9 by norm_num,log_pow,Nat.cast_ofNat]
  linarith only [y,log_two_small]

theorem log_eleven : 1/11 ≤ log (11/10) := by
  have z := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(11/10)⁻¹)
  rw [log_inv] at z
  norm_num at z
  linarith

theorem tall_small (t : 0 < B) (s : ℕ) :
    tallBound (3*s) (grid B (9^s*B)) mass ≤ exp (60 - (s:ℝ)/165) := by
  rw [tallBound,←mul_sum,grid_sum t (by positivity),Nat.cast_pow,Nat.cast_ofNat,log_pow,
    ←div_eq_inv_mul,←exp_log (by positivity : 0 < (11/10:ℝ)^(3*s)),←exp_sub,
    log_pow,Nat.cast_mul,Nat.cast_ofNat,exp_le_exp]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<600),
    mul_le_mul_of_nonneg_left log_nine (Nat.cast_nonneg s),
    mul_le_mul_of_nonneg_left log_eleven (Nat.cast_nonneg s)]

theorem rate_small (t : 0 < B) (s : ℕ) (u : 200 + 1200*9^s ≤ B) :
    rate (9^s*B) (3*s) * ((edge (9^s*B):ℝ) -
      ∑ i ∈ grid B (9^s*B), (i:ℝ) * floorMass i) ≤ (8/9:ℝ)^s := by
  refine (mul_le_mul_of_nonneg_left (residual_mass t (by positivity : 0 < (9:ℕ)^s) u)
    (rate_nn _ _)).trans ?_
  rw [rate,edge,pow_mul,show (2:ℝ)^3 = 8 by norm_num,div_pow,div_mul_eq_mul_div]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have y : 0 ≤ (8:ℝ)^s * 9^s * B := by positivity
  linarith only [y,show 0 ≤ (8:ℝ)^s by positivity]

def tail (s : ℕ) := exp (60 - (s:ℝ)/165) + (8/9:ℝ)^s
def mesh (s B : ℕ) := (300 + 600*(9:ℝ)^s*gap (3*s)) * (B:ℝ)⁻¹

theorem tail_limit : Tendsto tail atTop (𝓝 0) := by
  have u := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-(1:ℝ)/165)).le
    (exp_lt_one_iff.mpr (by norm_num))
  have g := (u.const_mul (exp 60)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 8/9) (by norm_num))
  rw [mul_zero,add_zero] at g
  refine g.congr fun s => ?_
  rw [tail,←exp_nat_mul,←exp_add]
  ring_nf

theorem mesh_limit (s : ℕ) : Tendsto (mesh s) atTop (𝓝 0) := by
  have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul
    (300 + 600*(9:ℝ)^s*gap (3*s))
  rwa [mul_zero] at t

theorem grid_bound (t : 0 < B) (s : ℕ) (u : 200 + 1200*9^s ≤ B) :
    1 - log 2 ≤ (∑ v ∈ deck B (9^s*B), weight v) + tail s + mesh s B := by
  have h := limiting_bound t (by positivity : 0 < 9^s*B) (3*s)
  have f := near_sum t (by positivity : 0 < (9:ℕ)^s) (3*s)
  rw [Nat.cast_pow,Nat.cast_ofNat] at f
  unfold bill at h
  unfold weight tail mesh
  linarith only [h,warning_sum t (9^s*B),f,tall_small t s,rate_small t s u]

end
end Erdos1189.Dense.GridMass
