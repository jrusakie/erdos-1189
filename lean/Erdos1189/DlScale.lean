import Erdos1189.Supply
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Basic

/-! A geometric interval supplies enough products at each scale.
All estimates are uniform in the requested quota. -/
namespace Erdos1189.Dense.Dl
open Finset Filter
open scoped Topology
noncomputable section

theorem absorb (C J : ℕ) : ∀ᶠ s : ℕ in atTop, C * (s+1)^J ≤ 32^s := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt J (by norm_num : (1:ℝ) < 32)).const_mul
    (↑(C * 2^J : ℕ) : ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_ge_atTop 1] with s h hs
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
  have he : C * 2^J * s^J < 32^s := by exact_mod_cast h
  calc
    _ ≤ C * (2*s)^J := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = C * 2^J * s^J := by rw [mul_pow,mul_assoc]
    _ ≤ _ := he.le

theorem band_gain (J : ℕ) : ∀ᶠ s : ℕ in atTop,
    (32^(s+2))^J ≤ 32^s * (Supply.band 32 s).card.choose J := by
  obtain ⟨s₀,full⟩ := Supply.blocks
  filter_upwards [eventually_ge_atTop s₀,absorb (2*J) 1,
    absorb ((32^2*2)^J * J.factorial) J] with s hs size room
  let L := (Supply.band 32 s).card
  have rich : 32^s ≤ (s+1)*L := full _ hs
  have hl : 2*J ≤ L := by
    rw [pow_one,mul_comm] at size
    exact Nat.le_of_mul_le_mul_left (size.trans rich) (Nat.succ_pos _)
  have he : 32^(s+2) ≤ (32^2*2)*(s+1)*(L+1-J) := by
    calc
      _ = 32^2 * 32^s := by rw [pow_add,mul_comm]
      _ ≤ 32^2 * ((s+1)*L) := Nat.mul_le_mul_left _ rich
      _ ≤ 32^2 * ((s+1)*(2*(L+1-J))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have hd : (L+1-J)^J ≤ J.factorial * L.choose J := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial _ _
  calc
    _ ≤ ((32^2*2)*(s+1)*(L+1-J))^J := Nat.pow_le_pow_left he _
    _ = ((32^2*2)^J * (s+1)^J) * (L+1-J)^J := by rw [mul_pow,mul_pow]
    _ ≤ ((32^2*2)^J * (s+1)^J) * (J.factorial * L.choose J) := Nat.mul_le_mul_left _ hd
    _ = ((32^2*2)^J * J.factorial * (s+1)^J) * L.choose J := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ room

theorem quota_band (K a : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ n^K →
    ∃ s : ℕ, a ≤ s ∧ 32^(s+1) ≤ n ∧ (32^(s+1))^(K+1) ≤ n*d ∧
      d ≤ (Supply.band 32 s).card.choose (K+1) := by
  let J := K+1
  let B := 32^J
  have hb : 1 < B := one_lt_pow₀ (by decide : 1 < (32:ℕ)) (Nat.succ_ne_zero K)
  obtain ⟨s₀,rich⟩ := eventually_atTop.1 (band_gain J)
  filter_upwards [eventually_ge_atTop (B^(max a s₀+1)),eventually_ge_atTop 1] with n hn np
  intro d dp hd
  have pn : n*d ≠ 0 := (Nat.mul_pos np dp).ne'
  let s := Nat.log B (n*d) - 1
  have lb : max a s₀+1 ≤ Nat.log B (n*d) :=
    (Nat.le_log_iff_pow_le hb pn).mpr (hn.trans (Nat.le_mul_of_pos_right _ dp))
  have hs : max a s₀ ≤ s := Nat.le_sub_one_of_lt lb
  have he : s+1 = Nat.log B (n*d) := Nat.sub_add_cancel (by omega)
  have heq (r : ℕ) : (32^r)^J = B^r := by rw [← pow_mul,Nat.mul_comm]; exact pow_mul _ _ _
  have low : (32^(s+1))^J ≤ n*d := by rw [heq,he]; exact Nat.pow_log_le_self _ pn
  have high : n*d < (32^(s+2))^J := by
    rw [heq,show s+2 = (Nat.log B (n*d)).succ by omega]
    exact Nat.lt_pow_succ_log_self hb _
  have le : 32^(s+1) ≤ n := by
    apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero K)).mp
    rw [pow_succ' n]
    exact low.trans (Nat.mul_le_mul_left _ hd)
  refine ⟨s,(le_max_left ..).trans hs,le,low,?_⟩
  have lim : 32^s ≤ n := (Nat.pow_le_pow_right (by decide) (Nat.le_succ s)).trans le
  exact Nat.le_of_mul_le_mul_left (high.le.trans ((rich s ((le_max_right ..).trans hs)).trans
    (Nat.mul_le_mul_right _ lim))) np

end
end Erdos1189.Dense.Dl
