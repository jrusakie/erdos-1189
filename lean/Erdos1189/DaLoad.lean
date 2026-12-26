import Erdos1189.DaLoadFactor

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

theorem load_bound {t : Dc.Data} {n : ℕ} (h : Layer n t.D t.V t.F)
    (hb : ∀ i ∈ t.bands, (∑ p ∈ t.F i, (p:ℝ)⁻¹) ≤ 2)
    (hm : t.V.card * (50*t.J)^t.J ≤ n)
    (hu : ∀ v ∈ t.V, ∀ S ∈ prefixes t.F v, ∀ p ∈ S, n*(∏ q ∈ S, t.d v q) ≤ p) :
    t.LoadBound := by
  intro H hh p hp out
  have hc : H.card ≤ t.J := by
    rcases hh with rfl|⟨v,hv,hs⟩
    · simp
    · exact prefix_le_card h hv hs
  have j : 0 < t.J := by unfold Data.J; have := h.good.large; omega
  have p0 : 0 < p := by
    obtain ⟨i,_,e⟩ := mem_biUnion.mp hp
    exact (h.part e).2.pos
  have n0 : 0 < n := by have := h.scale; omega
  let f := cellWeight H t.J p
  let K := ((50:ℝ)*t.J)^t.J
  have lim (v : Scope) (hv : v ∈ t.V) :
      ∑ S ∈ prefixes t.F v, ∏ q ∈ S, f q ≤ K := by
    rw [h.factor]
    calc
      _ ≤ ∏ _i ∈ v, (50:ℝ)*t.J := by
        apply prod_le_prod₀
        · exact fun _ _ => sum_nonneg fun _ _ => cell_pos ..
        · exact fun i hi => cell_total hc j (hb i (in_bands hv hi))
      _ ≤ K := by
        rw [prod_const]
        have e : v.card ≤ t.J := by unfold Data.J; have := h.good.residual _ hv; omega
        exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ 50*t.J by omega)) e
  calc
    _ ≤ ∑ _v ∈ t.V, K/n := by
      refine sum_le_sum fun v hv => ?_
      calc
        _ ≤ ∑ S ∈ (prefixes t.F v).filter (fun S => p ∈ S), (∏ q ∈ S, f q)/n := by
          refine sum_le_sum fun S hs => ?_
          obtain ⟨m,e⟩ := mem_filter.mp hs
          exact cell_charge (hu _ hv _ m _ e) e out p0 n0
        _ ≤ K/n := by
          rw [←sum_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => prod_nonneg fun _ _ => cell_pos ..).trans (lim _ hv)
    _ ≤ 1 := by
      rw [sum_const,nsmul_eq_mul,←mul_div_assoc,div_le_one (by positivity : 0 < (n:ℝ))]
      unfold K
      exact_mod_cast hm

end
end Erdos1189.Dense
