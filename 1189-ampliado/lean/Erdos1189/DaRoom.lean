import Erdos1189.DaPattern

namespace Erdos1189.Dense
open Finset Filter Topology Dc
open scoped Classical
noncomputable section

structure CanGrow (D : ℕ) (F : ℕ → ℕ → Scope) : Prop where
  sub : ∀ n i, F n i ⊆ band n i
  tm : ∀ i : ℕ, 0 < i → i+1 ≤ 300*D →
      Tendsto (fun n => ∑ p ∈ F n i, (p:ℝ)⁻¹) atTop (𝓝 (mass i))

variable {ε : ℝ} {D b n i : ℕ} {V : Pattern} {F : ℕ → ℕ → Scope} {v : Scope}

theorem CanGrow.mean (u : CanGrow D F) (g : Good D V) :
    ∀ᶠ n in atTop, ∀ i ∈ V.biUnion id, (∑ p ∈ F n i, (p:ℝ)⁻¹) ≤ 2 := by
  apply (eventually_all_finset _).mpr
  intro i hi
  obtain ⟨il,iu,_⟩ := g.range hi
  have pos : 0 < i := by omega
  have h := u.tm i pos (by omega)
  exact (h.eventually (gt_mem_nhds ((mass_le_one pos).trans_lt
    (by norm_num : (1:ℝ)<2)))).mono fun _ e => e.le

theorem axis_room {j a : ℕ} (hj : 0 < j) (hn : 0 < n)
    (h : 4*(n:ℝ)⁻¹ < (a:ℝ)/(n:ℝ)^j) :
    3*n^(j-1)+1 ≤ a := by
  have s := (lt_div_iff₀ (by positivity : 0 < (n:ℝ)^j)).mp h
  have e : (n:ℝ)^j = n*(n:ℝ)^(j-1) := by
    rw [←pow_succ',Nat.sub_add_cancel hj]
  rw [e,←mul_assoc, mul_assoc (4:ℝ) _ (n:ℝ),inv_mul_cancel₀ (by positivity),mul_one] at s
  have a1 : 4*n^(j-1) < a := by exact_mod_cast s
  omega

theorem CanGrow.room (u : CanGrow D F) (g : Targets ε D b V) :
    ∀ᶠ n in atTop, ∀ v ∈ pairs D V, ∀ i ∈ v,
      3*n^(300*D-1)+1 ≤ ∑ p ∈ F n i, cap n D b v p := by
  apply (eventually_all_finset _).mpr
  intro v hv
  apply (eventually_all_finset _).mpr
  intro i hi
  obtain ⟨mem,sz,lg⟩ := mem_filter.mp hv
  have gl := g.good.large
  have t := cap_limit g.good g.bpos u.sub u.tm mem hi
  simp only [splitExp,sz,ite_true] at t
  have r := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul (4:ℝ)
  rw [mul_zero] at r
  have a := lg _ hi
  have p := mul_pos (ratio_pos g.bpos) (mass_positive (by omega : 0 < i))
  obtain ⟨x,l,h⟩ := exists_between p
  filter_upwards [eventually_gt_atTop 0,r.eventually (gt_mem_nhds l),
    t.eventually (lt_mem_nhds h)] with n hn e z
  exact axis_room (by omega) hn (e.trans z)

end
end Erdos1189.Dense
