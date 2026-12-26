import Erdos1189.Bands
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A weak elementary prime supply, with no prime number theorem.
One analytic step followed by finite counting. -/
namespace Erdos1189.Supply
open Finset Filter Real
open scoped Topology
noncomputable section

theorem exp_bound (a : ℕ) : a+1 ≤ 32^a := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ]; omega

theorem log32 (a : ℕ) : log (↑(32^a : ℕ)) = a * 5 * log 2 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,show (32 : ℝ) = 2^5 by norm_num,log_pow,log_pow]
  push_cast
  ring

theorem coarse_lower (a : ℕ) :
    26 * 32^a ≤ (32^(a+1)).primeCounting * (5 * (a+1)) := by
  have lg : 0 < log 2 := log_pos (by norm_num)
  have he : (1:ℝ) < ↑(32^(a+1) : ℕ) := by
    exact_mod_cast one_lt_pow₀ (by decide : 1 < 32) (by omega : a+1 ≠ 0)
  have h := (div_le_iff₀ (log_pos he)).mp (Chebyshev.pi_ge (32^(a+1)))
  have hb : log (↑(32^(a+1) : ℕ) + 1) ≤ log 2 + log (↑(32^(a+1) : ℕ)) := by
    rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)]
    exact log_le_log (by positivity) (by linarith)
  rw [log32] at hb h
  have ha : (a : ℝ)+1 ≤ ↑(32^a : ℕ) := by exact_mod_cast exp_bound a
  have heq : (↑(32^(a+1) : ℕ) : ℝ) = ↑(32^a : ℕ) * 32 := by rw [pow_succ]; push_cast; rfl
  have e : (26:ℝ) * ↑(32^a : ℕ) ≤ ↑((32^(a+1)).primeCounting) * (5 * (↑a+1)) := by
    apply le_of_mul_le_mul_right _ lg
    rw [Nat.cast_add,Nat.cast_one,heq] at h
    rw [Nat.cast_add,Nat.cast_one,heq] at hb
    linarith only [h,hb,mul_le_mul_of_nonneg_right ha lg.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) lg.le]
  exact_mod_cast e

theorem coarse_upper :
    ∀ᶠ a : ℕ in atTop, (32^a).primeCounting * (5 * a) ≤ 4 * 32^a := by
  have ht : Tendsto (fun a : ℕ => (↑(32^a : ℕ) : ℝ)) atTop atTop := by
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have lg : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le
    (log_pos (by norm_num : (1:ℝ)<4))), ht.eventually (eventually_gt_atTop 1)] with a h ha
  rw [Nat.floor_natCast] at h
  have hu := (le_div_iff₀ (log_pos ha)).mp h
  rw [log32,show log 4 = 2*log 2 by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num] at hu
  have e : (↑((32^a).primeCounting) : ℝ) * (5 * (a:ℝ)) ≤ 4 * ↑(32^a : ℕ) := by
    apply le_of_mul_le_mul_right _ lg
    linarith only [hu]
  exact_mod_cast e

theorem blocks :
    ∃ a₀ : ℕ, ∀ a ≥ a₀, 32^a ≤ (a+1) * (band 32 a).card := by
  apply eventually_atTop.1
  filter_upwards [coarse_upper,eventually_ge_atTop 1] with a hu ha
  have hl := coarse_lower a
  have hs : Nat.primesLE (32^a) ⊆ Nat.primesLE (32^(a+1)) := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans (Nat.pow_le_pow_right (by decide) (by omega)),pr⟩
  rw [band,card_sdiff_of_subset hs,Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting,Nat.mul_sub]
  have h' := Nat.mul_le_mul_left ((32^a).primeCounting) (show a+1 ≤ 2*a by omega)
  apply Nat.le_sub_of_add_le
  nlinarith only [hu,hl,h']

theorem rich_powers : ∃ s₀ : ℕ, ∀ s ≥ s₀, Rich (32^s) := by
  obtain ⟨a₀,h⟩ := blocks
  exact ⟨max a₀ 9600,fun s hs => enough s ((le_max_right ..).trans hs)
    fun a ha => h a (((le_max_left ..).trans hs).trans ha)⟩
end
end Erdos1189.Supply
