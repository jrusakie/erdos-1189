import Erdos1189.DlRounded

/-! Limits for the maximal terminal quotas, first with the reserve
parameter fixed, then as the reserve fraction tends to zero. -/
namespace Erdos1189.Dense
open Finset Filter Topology
open scoped Classical
noncomputable section

variable {F : ℕ → ℕ → Scope} {D b i : ℕ} {V W : Pattern} {v : BandSet}

theorem cap_limit (gd : Good D V) (hb : 2 ≤ b) (sub : ∀ n i, F n i ⊆ band n i)
    (tm : ∀ i : ℕ, 0 < i → i+1 ≤ 300*D →
      Tendsto (fun n => ∑ p ∈ F n i, (p:ℝ)⁻¹) atTop (𝓝 (mass i)))
    (hv : v ∈ V) (hi : i ∈ v) :
    Tendsto (fun n => ((∑ p ∈ F n i, cap n D b v p : ℕ):ℝ)/(n:ℝ)^(splitExp D v i))
      atTop (𝓝 (ratio b * mass i)) := by
  obtain ⟨il,iu,_⟩ := gd.separated v hv i hi
  have main := (tm i (by omega) (by omega)).const_mul (ratio b)
  have cut := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul (b:ℝ)
  have lower := main.sub cut
  rw [mul_zero,sub_zero] at lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower main ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (Dl.cap_bounds (sub n i) hn hb (gd.split_bounds hv hi).1).1
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (Dl.cap_bounds (sub n i) hn hb (gd.split_bounds hv hi).1).2

theorem type_cap_limit (gd : Good D V) (hb : 2 ≤ b) (sub : ∀ n i, F n i ⊆ band n i)
    (tm : ∀ i : ℕ, 0 < i → i+1 ≤ 300*D →
      Tendsto (fun n => ∑ p ∈ F n i, (p:ℝ)⁻¹) atTop (𝓝 (mass i)))
    (hv : v ∈ V) :
    Tendsto (fun n => ((∏ i ∈ v, ∑ p ∈ F n i, cap n D b v p : ℕ):ℝ)/(n:ℝ)^(600*D))
      atTop (𝓝 (ratio b ^ v.card * weight v)) := by
  have h := tendsto_finsetProd v (fun i hi => cap_limit gd hb sub tm hv hi)
  rw [prod_mul_distrib,prod_const] at h
  refine h.congr fun n => ?_
  rw [prod_div_distrib,← Nat.cast_prod,Finset.prod_pow_eq_pow_sum,gd.split_sum hv]

theorem caps_limit (gd : Good D V) (hb : 2 ≤ b) (sub : ∀ n i, F n i ⊆ band n i)
    (tm : ∀ i : ℕ, 0 < i → i+1 ≤ 300*D →
      Tendsto (fun n => ∑ p ∈ F n i, (p:ℝ)⁻¹) atTop (𝓝 (mass i)))
    (hw : W ⊆ V) :
    Tendsto (fun n => ((∑ v ∈ W, ∏ i ∈ v, ∑ p ∈ F n i, cap n D b v p : ℕ):ℝ)/(n:ℝ)^(600*D))
      atTop (𝓝 (∑ v ∈ W, ratio b ^ v.card * weight v)) := by
  have h := tendsto_finsetSum W (fun v hv => type_cap_limit gd hb sub tm (hw hv))
  refine h.congr fun n => ?_
  rw [← sum_div,← Nat.cast_sum]

theorem ratio_one : Tendsto ratio atTop (𝓝 1) := by
  have r := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_sub 1
  unfold ratio
  simp only [one_div]
  rw [sub_zero] at r
  exact r

theorem ratio_limit (W : Pattern) :
    Tendsto (fun b : ℕ => ∑ v ∈ W, ratio b ^ v.card * weight v)
      atTop (𝓝 (∑ v ∈ W, weight v)) := by
  apply tendsto_finsetSum
  intro v _
  simpa only [one_pow,one_mul] using (ratio_one.pow v.card).mul_const (weight v)

end
end Erdos1189.Dense
