import Erdos1189.KmError

/-! A common positive integer power absorbs the logarithm at every
cardinality between consecutive floors. -/
namespace Erdos1189.Dense.Km
open Finset Filter Real Topology
open scoped Classical
noncomputable section

private theorem absorb {u k C : ℕ} {z : ℝ} (t : 20000^2 ≤ u)
    (h : log k ≤ (2:ℝ)^(C*u)) (p : 0 ≤ z) (v : z ≤ 20000*eps u) :
    log k * z^(2*C) ≤ 1 := by
  have b : (20000:ℝ)^2 ≤ 2^u := by exact_mod_cast t.trans Nat.lt_two_pow_self.le
  have q : (2:ℝ)^u*z^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p v 2) (by positivity)).trans ?_
    rw [eps,←div_eq_mul_one_div]
    field_simp
    exact b
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [mul_comm C u,pow_mul,pow_mul,←mul_pow]
  exact pow_le_one₀ (by positivity) q

theorem transfer (w : Reaches) : ∃ a : ℕ, 0 < a ∧ ∀ᶠ k : ℕ in atTop,
    log k * |(m k:ℝ)/k - (1-log 2)⁻¹|^a ≤ 1 ∧
    log k * (2*((((smooth (m k)).card - k : ℕ):ℝ))/k)^a ≤ 1 := by
  obtain ⟨C,p,g⟩ := log_upper
  obtain ⟨U,h⟩ := eventually_atTop.1 (error_bounds w)
  let R := max U (20000^2)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (start R),eventually_gt_atTop 0] with k hk y
  obtain ⟨u,t,l,r⟩ := bracket R hk
  have a : 20000^2 ≤ u := (le_max_right _ _).trans t
  have e := g u k (by omega) y r
  have f := h u ((le_max_left _ _).trans t) k l
  exact ⟨absorb a e (abs_nonneg _) f.1,
    absorb a e (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _))
      (Nat.cast_nonneg k)) f.2⟩

end
end Erdos1189.Dense.Km
