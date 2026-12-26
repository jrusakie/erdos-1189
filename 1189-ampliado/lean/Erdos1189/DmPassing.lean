import Erdos1189.DmAverage

namespace Erdos1189.Dense.GridMass
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b d i j k m n p q x B D K : ℕ} {u v w : BandSet}

/-! First take the limit in the integer base n, with the grid and
the cardinality threshold fixed. -/

def floorMass (i : ℕ) := mass i - mass i ^ 2

theorem fee_limit (u : 0 < i) :
    Tendsto (fun n => fee n i) atTop (𝓝 (mass i)) := band_limit i u

theorem lower_limit (v : 0 < i) (t : i < m) :
    Tendsto (fun n => lower n (n^m) i) atTop (𝓝 (floorMass i)) := by
  have x := slice_card_limit (power_top i v)
    ((power_top m (v.trans t)).eventually (eventually_gt_atTop 0))
  have g : Tendsto (fun n : ℕ => ((band n i).card:ℝ) * (↑(n^m):ℝ)⁻¹) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds x
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [power_le (show i+1 ≤ m from t)] with n y
    have e : band n i ⊆ slice (n^i) (n^m) := by
      intro p h
      obtain ⟨⟨u,l⟩,s⟩ := band_mem.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨u,l.trans y⟩,s⟩
    rw [←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card e)) (by positivity)
  have f := ((fee_limit v).sub ((fee_limit v).pow 2)).sub g
  rw [sub_zero] at f
  exact f

theorem at_grid (t : 0 < B) (h : i ∈ grid B D) : 0 < i ∧ i < 600*D :=
  ⟨t.trans_le (mem_Ico.mp h).1,(mem_Ico.mp h).2⟩

theorem bill_limit (t : 0 < B) (D K : ℕ) :
    Tendsto (fun n => bill B D K (fee n) (lower n (n^(600*D)))) atTop
      (𝓝 (bill B D K mass floorMass)) := by
  unfold bill tallBound
  refine Tendsto.add (Tendsto.add (Tendsto.add (Tendsto.add ?_ ?_) ?_) ?_) ?_
  · refine tendsto_finsetSum _ fun v m => tendsto_finsetProd _ fun i e => ?_
    exact fee_limit (at_grid t ((mem_deck.mp m).1 e)).1
  · exact tendsto_finsetSum _ fun i e => fee_limit (at_grid t (mem_filter.mp e).1).1
  · refine tendsto_finsetSum _ fun i m => tendsto_finsetSum _ fun j e => ?_
    exact (fee_limit (at_grid t m).1).mul (fee_limit (Nat.zero_lt_of_lt (mem_Ico.mp e).1))
  · exact ((Real.continuous_exp.tendsto _).comp (tendsto_finsetSum (grid B D) fun i m =>
      (fee_limit (at_grid t m).1).const_mul (1/10:ℝ))).const_mul _
  · exact ((tendsto_finsetSum _ fun i e =>
      (lower_limit (at_grid t e).1 (at_grid t e).2).const_mul (i:ℝ)).const_sub _).const_mul _

theorem limiting_bound (t : 0 < B) (v : 0 < D) (K : ℕ) :
    1 - log 2 ≤ bill B D K mass floorMass := by
  have y := smooth_limit.comp (power_top (600*D) (by positivity))
  exact le_of_tendsto_of_tendsto y (bill_limit t D K)
    ((eventually_gt_atTop 1).mono fun n e => average_bound e B D K)

end
end Erdos1189.Dense.GridMass
