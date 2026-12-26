import Erdos1189.Stock
import Erdos1189.Equivalent

/-! Output-size comparison for exact enumeration. This is separate from the
faster pointwise calculation of the first height using matching. -/
namespace Erdos1189.Catalogue
open Erdos1189BBMST Count1189 Filter Asymptotics

theorem size_bound {ε : ℝ} (e : 0 < ε) : ∀ᶠ k : ℕ in atTop,
    irreducibleCount k ≤ volume k ∧
    (volume k : ℝ) ≤ (irreducibleCount k : ℝ) ^ (1+ε) := by
  have c : 0 < C := by
    have := bbmstTau_pos
    unfold C
    positivity
  let d := C*ε/2
  have ds : 0 < d := by unfold d; positivity
  have b : (C+d)/(1+ε) < C := (div_lt_iff₀ (by positivity)).mpr (by unfold d; nlinarith)
  filter_upwards [volume_bound d ds,below finiteCounts primeLimit b,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with k up h hk
  have z : 0 < scale k := by
    rw [scale_eq hk]
    exact mul_pos (by positivity) (scales hk).2.1
  refine ⟨(candidates_ok k).2.1,le_trans up ?_⟩
  have g := (lt_div_iff₀ z).mp h.2
  rw [div_mul_eq_mul_div] at g
  have w := (div_lt_iff₀ (by positivity : 0 < 1+ε)).mp g
  rw [Real.rpow_def_of_pos h.1]
  exact Real.exp_le_exp.mpr w.le


open Real

theorem log_cost (D : ℕ) {u : ℝ} (p : 0 < u) : ∀ᶠ k : ℕ in atTop,
    (D:ℝ) * log k ≤ u * Y k := by
  let t := min 1 (u/((D:ℝ)+1))
  have ta : 0 < t := lt_min zero_lt_one (by positivity)
  have tb : t ≤ 1 := min_le_left _ _
  have tc : (D:ℝ)*t ≤ u :=
    calc (D:ℝ)*t ≤ t*(D+1) := by nlinarith
         _ ≤ u := (le_div_iff₀ (by positivity : 0 < (D:ℝ)+1)).mp (min_le_right _ _)
  have lim := (isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < ((3:ℕ):ℝ)⁻¹)).tendsto_div_nhds_zero
  filter_upwards [(lim.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds ta),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with k v hk
  have lg := Real.log_pos hk
  have kp : 0 < (k:ℝ) := by linarith
  let z := (k:ℝ) ^ (((3:ℕ):ℝ)⁻¹)
  have zp : 0 < z := by unfold z; positivity
  have low : log k ≤ t*z := ((div_lt_iff₀ zp).mp v).le
  have cap : log k ≤ z := low.trans (mul_le_of_le_one_left zp.le tb)
  have zY : z ≤ Y k := by
    refine (Real.le_sqrt zp.le (by positivity)).mpr ((le_div_iff₀ lg).mpr ?_)
    exact (mul_le_mul_of_nonneg_left cap (sq_nonneg z)).trans_eq (by
      rw [←pow_succ]; exact Real.rpow_inv_natCast_pow kp.le (by decide : 3 ≠ 0))
  exact (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg D)).trans
    (by rw [←mul_assoc]; exact mul_le_mul tc zY zp.le p.le)

theorem overhead (D : ℕ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ k : ℕ in atTop,
    ((k:ℝ) ^ (D*k)) ≤ (irreducibleCount k : ℝ) ^ ε := by
  have c : 0 < C := by
    have := bbmstTau_pos
    unfold C
    positivity
  filter_upwards [log_cost D (by positivity : 0 < C/2*ε),
    below finiteCounts primeLimit (by linarith : C/2 < C),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with k f h hk
  have z : 0 < scale k := by
    rw [scale_eq hk]
    exact mul_pos (by positivity) (scales hk).2.1
  have g := ((lt_div_iff₀ z).mp h.2).le
  rw [scale_eq hk] at g
  rw [Real.rpow_def_of_pos h.1, ←Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  push_cast
  calc (D:ℝ) * k * log k = k * (D * log k) := by ring
       _ ≤ k * (C/2 * ε * Y k) := mul_le_mul_of_nonneg_left f (by positivity)
       _ = (C/2 * (k * Y k)) * ε := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right g e.le

theorem output_power (D : ℕ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ k : ℕ in atTop,
    (volume k : ℝ) * (k:ℝ) ^ (D*k) ≤ (irreducibleCount k : ℝ) ^ (1+ε) := by
  have d := half_pos e
  have c : 0 < C := by
    have := bbmstTau_pos
    unfold C
    positivity
  filter_upwards [size_bound d,overhead D d,below finiteCounts primeLimit c] with k g h p
  apply (mul_le_mul g.2 h (by positivity) (by positivity)).trans_eq
  rw [←Real.rpow_add p.1]
  congr 1
  ring

end Erdos1189.Catalogue
