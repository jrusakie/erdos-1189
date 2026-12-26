import Erdos1189.DaCover
import Erdos1189.DlTotal

namespace Erdos1189.Dense
open Finset Filter Topology Dc
open scoped Classical
noncomputable section

def shareMass (b : ℕ) (v : Scope) := ratio b ^ v.card * weight v

structure Targets (ε : ℝ) (D b : ℕ) (V : Pattern) : Prop where
  good : Good D V
  bpos : 2 ≤ b
  min : 1-Real.log 2 - ε/2 < ∑ v ∈ V, shareMass b v
  max : (∑ v ∈ V, shareMass b v) < 1-Real.log 2 + ε
  pairs : (1:ℝ)/200000 < ∑ v ∈ Dense.pairs D V, shareMass b v
  tiny : ∀ v ∈ Dense.pairs D V, shareMass b v < ε/8

theorem mass_positive {i : ℕ} (hi : 0 < i) : 0 < mass i :=
  lt_of_lt_of_le (by positivity) (GridMass.mass_bounds hi).1

theorem mass_le_one {i : ℕ} (hi : 0 < i) : mass i ≤ 1 := by
  simpa using GridMass.mass_cap (by decide : 0 < 1) hi

theorem ratio_pos {b : ℕ} (hb : 2 ≤ b) : 0 < ratio b := by
  have t : (2:ℝ) ≤ b := by exact_mod_cast hb
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (b:ℝ))).mpr (by linarith))

theorem pair_light {b D : ℕ} {V : Pattern} {v : Scope} (hb : 2 ≤ b)
    (hd : 0 < D) (hv : v ∈ pairs D V) : shareMass b v ≤ (D:ℝ)⁻¹ := by
  obtain ⟨_,hc,lg⟩ := mem_filter.mp hv
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp hc
  have il := lg i (by simp)
  have jl := lg j (by simp)
  have p := mass_positive (show 0 < i by omega)
  have q := mass_positive (show 0 < j by omega)
  rw [shareMass,weight,prod_pair ne]
  refine le_trans (mul_le_of_le_one_left (mul_pos p q).le
    (pow_le_one₀ (ratio_pos hb).le (sub_le_self _ (by positivity)))) ?_
  exact (mul_le_of_le_one_right p.le (mass_le_one (by omega : 0 < j))).trans
    (GridMass.mass_cap hd (by omega))

theorem choose_targets {ε : ℝ} (pos : 0 < ε) : ∃ D b V, Targets ε D b V := by
  obtain ⟨L,hl⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.eventually
      (gt_mem_nhds (show (0:ℝ)<ε/8 by positivity)))
  obtain ⟨D,V,d,g,lo,hi,bulk⟩ := abundant (show (0:ℝ) < ε/4 by positivity) L
  have l := (ratio_limit V).eventually (lt_mem_nhds
    (show 1-Real.log 2 - ε/2 < ∑ v ∈ V, weight v by linarith))
  have u := (ratio_limit V).eventually (gt_mem_nhds
    (show (∑ v ∈ V, weight v) < 1-Real.log 2 + ε by linarith))
  have y := (ratio_limit (pairs D V)).eventually (lt_mem_nhds
    (show (1:ℝ)/200000 < ∑ v ∈ pairs D V, weight v by linarith))
  obtain ⟨b,hb,h1,h2,h3⟩ := ((eventually_ge_atTop (2:ℕ)).and (l.and (u.and y))).exists
  refine ⟨D,b,V,g,hb,h1,h2,h3,fun v hv => ?_⟩
  exact (pair_light hb (by have := g.large; omega : 0 < D) hv).trans_lt (hl D d)

end
end Erdos1189.Dense
