import Erdos1189.DmKeep

namespace Erdos1189.Dense.Early
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {i J n : ℕ}

theorem band_card_top (h : 0 < i) : Tendsto (fun n => (band n i).card) atTop atTop := by
  have p : 0 < mass i := lt_of_lt_of_le (by positivity) (GridMass.mass_bounds h).1
  have g : Tendsto (fun n : ℕ => mass i / 2 * n) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (half_pos p)
  apply tendsto_atTop.2
  intro b
  filter_upwards [g.eventually (eventually_ge_atTop (b:ℝ)),
    (band_limit i h).eventually (lt_mem_nhds (half_lt_self p)),eventually_gt_atTop 0]
    with n y u t
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine y.trans ((mul_le_mul_of_nonneg_right u.le (Nat.cast_nonneg _)).trans ?_)
  rw [sum_mul]
  have z : ((band n i).card:ℝ) = ∑ _p ∈ band n i, (1:ℝ) := by simp
  rw [z]
  refine sum_le_sum fun p e => ?_
  have l := (GridMass.band_mem.mp e).1.1
  have w : n ≤ p := (Nat.le_self_pow h.ne' _).trans l.le
  rw [←div_eq_inv_mul]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr w) (by positivity)

theorem base_top (h : 0 < i) (t : 0 < J) :
    Tendsto (fun n => baseSize J n i) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [(band_card_top h).eventually (eventually_ge_atTop (a^J))] with n v
  exact (Nat.le_nthRoot_iff t.ne').mpr v

theorem root_ratio (h : 0 < i) (t : 0 < J) :
    Tendsto (fun n => ((baseSize J n i:ℝ) / ((baseSize J n i:ℝ)+1))^J)
      atTop (𝓝 1) := by
  have q := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (base_top h t)
  have f : Tendsto (fun n => (baseSize J n i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) q
  have w := (f.inv_tendsto_atTop.const_sub 1).pow J
  rw [sub_zero,one_pow] at w
  refine w.congr fun n => ?_
  change (1 - ((baseSize J n i:ℝ)+1)⁻¹)^J = _
  congr 1
  field_simp
  ring

theorem kept_limit (h : 0 < i) (t : 0 < J) :
    Tendsto (fun n => total (kept J n i)) atTop (𝓝 (mass i)) := by
  have q := (root_ratio h t).mul (band_limit i h)
  rw [one_mul] at q
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le q (band_limit i h)
    (fun n => kept_lower t n i) (fun n => total_upper (base_pow t n i))

theorem base_le (v : i+1 ≤ J) (t : 0 < n) :
    baseSize J n i ≤ n := by
  have y : 0 < J := by omega
  have z : (band n i).card ≤ n^(i+1) := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ioc]
    exact Nat.sub_le _ _
  exact (Nat.pow_left_strictMono y.ne').le_iff_le.mp
    ((base_pow y n i).trans (z.trans (pow_le_pow_right₀ t v)))

end
end Erdos1189.Dense.Early
