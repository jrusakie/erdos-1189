import Erdos1189.DmSaturation

namespace Erdos1189.Dense
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b : ℝ} {k n J : ℕ}

/-! Adjacent power scales overlap eventually. This interpolates the
saturation hypothesis without assuming monotonicity of the minimum. -/

theorem adjacent_scales (h : a < b) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, a * ((n:ℝ)+1)^J ≤ b * (n:ℝ)^J := by
  have t := (((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_add 1).pow J).const_mul a
  rw [add_zero,one_pow,mul_one] at t
  filter_upwards [t.eventually (gt_mem_nhds h),eventually_gt_atTop 0] with n e v
  change a * (1+(n:ℝ)⁻¹)^J < b at e
  have q := mul_le_mul_of_nonneg_right e.le (by positivity : 0 ≤ (n:ℝ)^J)
  rw [mul_assoc,←mul_pow,add_mul,one_mul,inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0)] at q
  exact q

theorem interpolate (t : 0 < J) (p : 0 < b) (l : a < b) (N : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ n ≥ N, a * (n:ℝ)^J ≤ (k:ℝ) ∧ (k:ℝ) ≤ b * (n:ℝ)^J := by
  obtain ⟨M,g⟩ := eventually_atTop.1 (adjacent_scales l J)
  have f : Tendsto (fun n : ℕ => b * (n:ℝ)^J) atTop atTop := by
    have e := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (power_top J t)).const_mul_atTop p
    simpa only [Function.comp_apply,Nat.cast_pow] using e
  let R := max M N
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (b * (R:ℝ)^J))] with k v
  have e : ∃ n : ℕ, (k:ℝ) ≤ b * (n:ℝ)^J :=
    (f.eventually (eventually_ge_atTop (k:ℝ))).exists
  have u := Nat.find_spec e
  have w : R < Nat.find e := by
    by_contra! h
    exact v.not_ge (u.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) J) p.le))
  have j := (le_max_right M N).trans_lt w
  have z := (le_max_left M N).trans_lt w
  refine ⟨Nat.find e,j.le,?_,u⟩
  have d := g (Nat.find e - 1) (by omega)
  have m := lt_of_not_ge (Nat.find_min e (show Nat.find e-1 < Nat.find e by omega))
  rw [←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ Nat.find e)] at d
  exact d.trans m.le

theorem Saturation.cover (h : Saturation) (u : a < 1 - log 2) :
    ∀ᶠ k : ℕ in atTop, ∃ x : ℕ, a * x ≤ (k:ℝ) ∧
      ∃ A, IsIrreducibleCoveringSet A ∧ A.card = k ∧ ∀ z ∈ A, z ≤ x := by
  have c := sub_pos.mpr u
  have w := sub_pos.mpr (log_lt_sub_one_of_pos
    (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1) |>.trans_eq (by norm_num : (2:ℝ)-1=1))
  obtain ⟨ε,y,z⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/100000000)
    (lt_min w (half_pos c)))
  obtain ⟨l,g⟩ := lt_min_iff.mp z
  obtain ⟨v,f⟩ := lt_min_iff.mp g
  obtain ⟨D,r,e⟩ := h ε y l
  obtain ⟨N,m⟩ := eventually_atTop.1 e
  have b := interpolate (show 0 < 600*D by omega) (sub_pos.mpr v)
    (by linarith : 1 - log 2 - 2*ε < 1 - log 2 - ε) N
  filter_upwards [b] with k t
  obtain ⟨n,j,q,o⟩ := t
  refine ⟨n^(600*D),?_,m n j k q o⟩
  rw [Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_right (by linarith only [f] : a ≤ 1 - log 2 - 2*ε)
    (by positivity)).trans q

end
end Erdos1189.Dense
