import Erdos1189.KmSelect
import Erdos1189.KmSmooth

/-! Simultaneous control of the minimum and the number of missing
smooth labels. Both estimates use the same accuracy index. -/
namespace Erdos1189.Dense.Km
open Finset Filter Real Topology
open scoped Classical
noncomputable section

private theorem balance {M k z ε c : ℝ} (p : 0 < k) (t : 0 ≤ M) (e : 0 < ε)
    (u : ε ≤ 1/100) (g : 1/6 ≤ c) (h : k ≤ z) (r : z ≤ c*M + 200*ε*M)
    (l : (c-2*ε)*M ≤ k) :
    |M/k-c⁻¹| ≤ 20000*ε ∧ 2*(z-k)/k ≤ 20000*ε := by
  have v : 0 < c := by linarith only [g]
  have a : M ≤ 10*k := by
    have d : 1/10 ≤ c-2*ε := by linarith only [g,u]
    linarith only [l,mul_le_mul_of_nonneg_right d t]
  have b := mul_le_mul_of_nonneg_left a e.le
  have f := mul_le_mul_of_nonneg_right g (mul_pos e p).le
  have y := mul_pos e p
  constructor
  · have w : M/k-c⁻¹ = (c*M-k)/(c*k) := by field_simp
    rw [w,abs_le,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> linarith only [l,h,r,b,f,y]
  · rw [div_le_iff₀ p]
    linarith only [l,r,b,y]

theorem error_bounds (w : Reaches) : ∀ᶠ u in atTop, ∀ k ≥ start u,
    |(m k:ℝ)/k - (1-log 2)⁻¹| ≤ 20000*eps u ∧
    2*((((smooth (m k)).card - k : ℕ):ℝ))/k ≤ 20000*eps u := by
  obtain ⟨K,g⟩ := eventually_atTop.1 (answer_top.eventually smooth_upper)
  filter_upwards [fit w,D_large,eventually_ge_atTop 100,eventually_ge_atTop K] with u hu hd t v
  intro k hk
  have e := (start_grows u).trans hk
  have a : 5 ≤ k := by omega
  have p : 0 < k := by omega
  have s : k ≤ m k := (Nat.le_succ k).trans (Grid.size_lower (answer_least a).1)
  have f : (2:ℝ)^u ≤ log (m k) := log_lower hd (hk.trans s)
  have z : (log (m k))⁻¹ ≤ eps u := by
    rw [eps,one_div]
    exact inv_anti₀ (by positivity) f
  have r : ((smooth (m k)).card:ℝ) ≤ (1-log 2)*(m k:ℝ) + 200*eps u*(m k:ℝ) := by
    refine (g k (v.trans e)).trans (add_le_add le_rfl ?_)
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (m k))]
  rw [Nat.cast_sub (answer_count a)]
  exact balance (Nat.cast_pos.mpr p) (Nat.cast_nonneg (m k)) (eps_pos u)
    (eps_small t) (by linarith only [GridMass.log_two_small]) (Nat.cast_le.mpr (answer_count a))
    r (hu k hk)

end
end Erdos1189.Dense.Km
