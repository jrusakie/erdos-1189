import Erdos1189.KlData
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log

/-! Scale comparisons. Only exponents are compared in the large
height estimates; no term requires evaluating the height. -/
namespace Erdos1189.Dense.Kl
open Finset Filter Real
open scoped Classical
noncomputable section

variable {S T M R : Scope} {n t p q H D s : ℕ}

theorem poly_exp (C k : ℕ) : ∀ᶠ D : ℕ in atTop, C * D^k ≤ 2^D := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).const_mul
    (C:ℝ)
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with D h
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h.le

theorem poly_step {i j : ℕ} (a : i < j) {C : ℕ} (c : C ≤ D) (dp : 0 < D) :
    C * D^i ≤ D^j := by
  exact (Nat.mul_le_mul_right _ c).trans (by
    rw [←pow_succ']; exact Nat.pow_le_pow_right dp a)

theorem power32 (i : ℕ) : 32^i = (2:ℕ)^(5*i) := by
  rw [pow_mul]
  rfl

theorem small_power (dp : 10 ≤ D) :
    32^(D+1) ≤ 2^(D^2) := by
  rw [power32]
  exact Nat.pow_le_pow_right (by decide)
    ((show 5*(D+1) ≤ 10*D by omega).trans
      ((Nat.mul_le_mul_right _ dp).trans_eq (pow_two D).symm))

theorem base_limit (dp : 10 ≤ D) (hn : 2^(D^1000) ≤ n) :
    (32^(D+1))^(D^220) ≤ n := by
  refine le_trans (Nat.pow_le_pow_left (small_power dp) _) ?_
  rw [← pow_mul,←pow_add]
  exact (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by decide))).trans hn

theorem later_limit (dp : 10 ≤ D) :
    32^(D^210+1) ≤ 2^(D^220) := by
  rw [power32]
  have z : 1 ≤ D^210 := Nat.one_le_pow _ _ (by omega)
  exact Nat.pow_le_pow_right (by decide)
    ((show 5*(D^210+1) ≤ 10*D^210 by omega).trans (poly_step (by decide) dp (by omega)))

theorem height_sieve (dp : 10 ≤ D) (hn : 2^(D^1000) ≤ n) :
    2^D * (2^(D^200))^D ≤ n := by
  refine le_trans ?_ hn
  rw [←pow_mul, ←pow_add, ←pow_succ]
  exact Nat.pow_le_pow_right (by decide)
    ((show D+D^(200+1) ≤ 2*D^(200+1) by
      have := Nat.le_self_pow (by decide : 200+1 ≠ 0) D
      omega).trans (poly_step (by decide) (by omega) (by omega)))

theorem later_large (dp : 10 ≤ D) {j : ℕ} (hj : 210 ≤ j) :
    2^(D^200) ≤ 32^(D^j) := by
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.pow_le_pow_right (show 0 < D by omega) (by omega : 200 ≤ j))).trans
      (Nat.pow_le_pow_left (by decide) _)

theorem many_early : ∀ᶠ D : ℕ in atTop,
    D^220 ≤ (Supply.band 32 D).card := by
  obtain ⟨s₀,full⟩ := Supply.blocks
  filter_upwards [eventually_ge_atTop s₀,Dl.absorb 1 221] with D hl hb
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos D)
  refine le_trans ?_ (hb.trans (full _ hl))
  rw [one_mul,show 221 = 220+1 from rfl,pow_succ' (D+1) 220]
  exact Nat.mul_le_mul_left (D+1) (Nat.pow_le_pow_left (Nat.le_succ D) 220)

def Zone (D : ℕ) (M : Scope) : Prop :=
  ∀ p ∈ M, Nat.Prime p ∧ 2^(D^2) < p ∧ p ≤ 2^(D^200)

end
end Erdos1189.Dense.Kl
