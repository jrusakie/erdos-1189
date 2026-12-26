import Erdos1189.DmThin

/-! A finite pattern of arbitrarily fine resolution captures all but ε
of the smooth density and contains a uniform supply of two-band pairs. -/
namespace Erdos1189.Dense
open Finset Filter Real Topology GridMass
open scoped Classical
noncomputable section

theorem abundant {ε : ℝ} (h : 0 < ε) (L : ℕ) :
    ∃ D V, L ≤ D ∧ Abundant ε D V := by
  have p := half_pos h
  obtain ⟨s,e⟩ := (tail_limit.eventually (gt_mem_nhds p)).exists
  obtain ⟨B,t,b,l,m,g⟩ := (((eventually_ge_atTop (100:ℕ)).and
    ((eventually_ge_atTop (200+1200*9^s)).and ((eventually_ge_atTop L).and
    (((mesh_limit s).eventually (gt_mem_nhds p)).and
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.eventually (gt_mem_nhds h))))))).exists
  have y : B ≤ 9^s*B := Nat.le_mul_of_pos_left B (by positivity)
  have f := grid_bound (by omega : 0 < B) s b
  have a : 1 - log 2 - ε ≤ ∑ v ∈ deck B (9^s*B), weight v := by
    linarith only [e,m,f]
  obtain ⟨V,u⟩ := thin t y g.le a
  exact ⟨_,V,l.trans y,u⟩

end
end Erdos1189.Dense
