import Erdos1189.CodeVolume
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-! No accuracy threshold has to be supplied by an analyst. -/
namespace Erdos1189BBMST
open Filter Real

theorem plan_large {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, ∀ b : ℕ, a * √((k:ℝ) * log k) ≤ b → k ≤ b^2 := by
  have t : Tendsto (fun k : ℕ => Real.log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop (1/a^2))] with k hk
  intro b g
  have h : 1 ≤ log k * a^2 := (div_le_iff₀ (by positivity)).mp hk
  have hp : 0 ≤ log k := le_trans (by positivity) hk
  have g' : (k : ℝ) ≤ (b:ℝ)^2 := calc
    (k:ℝ) ≤ (k:ℝ) * (log k * a^2) := le_mul_of_one_le_right (by positivity) h
    _ = (a * √((k:ℝ) * log k))^2 := by rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
    _ ≤ (b:ℝ)^2 := pow_le_pow_left₀ (by positivity) g _
  exact_mod_cast g'

theorem plan_visible {k : ℕ} (hk : 0 < (k:ℝ)) : √((k:ℝ)*log k) ≤ k := by
  rw [Real.sqrt_le_iff]
  refine ⟨hk.le, ?_⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hk).trans (sub_le_self _ zero_le_one))
    hk.le

theorem plan_analytic {η : ℝ} (pos : 0 < η) (sm : η ≤ 1 / 10) :
    ∀ᶠ k : ℕ in atTop, ∀ M K : ℕ,
    0 < (k:ℝ) → M = ⌊η ^ 3 * √((k:ℝ)*log k)⌋₊ → 2 ≤ M → 1 ≤ K →
    η ^ 3 * √((k:ℝ)*log k)/2 ≤ ((M-1 : ℕ):ℝ) →
    η ^ 5 * √((k:ℝ)*log k) ≤ (K:ℝ) →
    (K:ℝ) ≤ 2 * η ^ 5 * √((k:ℝ)*log k) →
    volume k ≤ (packet k M (Nat.sqrt k+2) K).1 := by
  filter_upwards [plan_large (show 0 < η^3/2 by positivity),
    plan_large (show 0 < η^5 by positivity)] with k m n
  intro M K hk he m₂ k₁ am ak bk
  have g := plan_visible hk
  have b : η^3 ≤ 1 := pow_le_one₀ pos.le (by linarith)
  have c : 2*η^5 ≤ 1 := by
    have := pow_le_pow_left₀ pos.le sm 5
    linarith
  have bm : M ≤ k := by
    rw [he]
    exact Nat.floor_le_of_le ((mul_le_of_le_one_left (by positivity) b).trans g)
  have bk' : K ≤ k := by
    exact_mod_cast (bk.trans ((mul_le_of_le_one_left (by positivity) c).trans g))
  exact volume_le (by omega) (by omega)
    ⟨m₂,k₁,m _ (by rw [div_mul_eq_mul_div]; exact am),n _ ak⟩

end Erdos1189BBMST
