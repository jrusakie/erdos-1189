import Erdos1189.KmTotal

/-! The two errors in the finite grid estimate, divided by the target
accuracy. The gap grows only linearly with the truncation length. -/
namespace Erdos1189.Dense.Km
open Finset Filter Real Topology GridMass
open scoped Classical
noncomputable section

theorem s_growth : Tendsto s atTop atTop :=
  tendsto_atTop_mono (fun u => show u ≤ s u by unfold s; omega) tendsto_id

theorem tail_relative : Tendsto (fun u => (2:ℝ)^u * tail (s u)) atTop (𝓝 0) := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (log 2 - 1000/165)).le
    (exp_lt_one_iff.mpr (by linarith only [log_two_small]))
  have q (j : ℕ) (h : 7 ≤ j) : 2*(8/9:ℝ)^j < 1 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,←mul_assoc]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt (by norm_num)
  have f := (t.const_mul (exp 60)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (q 1000 (by decide)))
  rw [mul_zero,add_zero] at f
  refine f.congr fun u => ?_
  change exp 60 * exp (log 2 - 1000/165)^u + (2*(8/9:ℝ)^1000)^u = _
  rw [tail,mul_add,s,pow_mul,mul_pow,←exp_nat_mul,←exp_add]
  congr 1
  rw [←exp_log (by positivity : 0 < (2:ℝ)^u),←exp_add,log_pow,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

theorem mesh_coeff (j : ℕ) :
    300 + 600*(9:ℝ)^j*gap (3*j) ≤ 200000*18^j := by
  have g : gap (3*j) ≤ 309*2^j := by
    unfold gap
    have t : j < 2^j := Nat.lt_two_pow_self
    omega
  have z : (gap (3*j):ℝ) ≤ 309*(2:ℝ)^j := by exact_mod_cast g
  have p := mul_le_mul_of_nonneg_left z (show 0 ≤ 600*(9:ℝ)^j by positivity)
  have l : (1:ℝ) ≤ 18^j := one_le_pow₀ (by norm_num)
  rw [show (18:ℝ) = 9*2 by norm_num,mul_pow] at l ⊢
  linarith only [p,l]

theorem mesh_relative (u : ℕ) :
    (2:ℝ)^u * mesh (s u) (B u) ≤ 200000*(36/100:ℝ)^(s u) := by
  have p : (2:ℝ)^u ≤ 2^(s u) := pow_le_pow_right₀ (by norm_num) (by unfold s; omega)
  rw [mesh,B,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul p (mul_le_mul_of_nonneg_right (mesh_coeff (s u)) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  rw [show (36:ℝ) = 2*18 by norm_num,div_pow,mul_pow,div_eq_mul_inv]
  ring

theorem large_B : ∀ᶠ u in atTop, 200+1200*9^(s u) ≤ B u := by
  filter_upwards [s_growth.eventually (eventually_ge_atTop (1400:ℕ))] with u hu
  have t : 1400 ≤ 2^(s u) := hu.trans Nat.lt_two_pow_self.le
  calc
    _ ≤ 1400*9^(s u) := by have := pow_pos (by decide : 0 < (9:ℕ)) (s u); omega
    _ ≤ 2^(s u)*9^(s u) := Nat.mul_le_mul_right _ t
    _ ≤ B u := by rw [←mul_pow]; exact Nat.pow_le_pow_left (by decide) _

theorem mesh_small : ∀ᶠ u in atTop, mesh (s u) (B u) ≤ eps u / 8 := by
  have f := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 36/100)
    (by norm_num)).comp s_growth).const_mul 200000
  rw [mul_zero] at f
  filter_upwards [f.eventually (gt_mem_nhds (show (0:ℝ)<1/8 by norm_num))] with u hu
  have v := (mesh_relative u).trans hu.le
  rw [eps,div_right_comm,le_div_iff₀ (by positivity),mul_comm]
  exact v

theorem tail_small : ∀ᶠ u in atTop, tail (s u) ≤ eps u / 8 := by
  filter_upwards [tail_relative.eventually (gt_mem_nhds (show (0:ℝ)<1/8 by norm_num))] with u hu
  rw [eps,div_right_comm,le_div_iff₀ (by positivity),mul_comm]
  exact hu.le

theorem deck_exists : ∀ᶠ u in atTop, (D u:ℝ)⁻¹ ≤ eps u/8 ∧
    ∃ V, Abundant (eps u/4) (D u) V := by
  filter_upwards [large_B,mesh_small,tail_small] with u g p q
  have h : 0 < B u := by omega
  have d : B u ≤ D u := Nat.le_mul_of_pos_left _ (by positivity)
  have y : (B u:ℝ)⁻¹ ≤ eps u/8 := by
    refine le_trans ?_ p
    rw [mesh]
    exact le_mul_of_one_le_left (by positivity) (by
      linarith only [show 0 ≤ 600*(9:ℝ)^s u*gap (3*s u) by positivity])
  have e := grid_bound h (s u) g
  refine ⟨(inv_anti₀ (by positivity) (Nat.cast_le.mpr d)).trans y,
    thin (by omega) d (by linarith only [y,show 0 ≤ (B u:ℝ)⁻¹ by positivity]) ?_⟩
  unfold D
  linarith only [p,q,e]

end
end Erdos1189.Dense.Km
