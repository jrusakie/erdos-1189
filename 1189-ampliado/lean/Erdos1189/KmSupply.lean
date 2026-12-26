import Erdos1189.KmTail

/-! A choice of the whole supply for every height at or above the floor. -/
namespace Erdos1189.Dense.Km
open Finset Filter Real Early
open scoped Classical
noncomputable section

variable {d n i : ℕ} {V : Pattern} {v : BandSet} {ε : ℝ}

theorem few (g : Good d V) : V.card ≤ 2^(600*d) := by
  have t : V ⊆ (Finset.range (600*d)).powerset := by
    intro w hw
    refine mem_powerset.mpr (fun j hj => mem_range.mpr ?_)
    have := (g.separated w hw j hj).2.1
    omega
  simpa only [card_powerset,card_range] using card_le_card t

theorem pair_weight (p : 0 < d) (hv : v ∈ pairs d V) :
    weight v ≤ (200*(d:ℝ))⁻¹ := by
  obtain ⟨_,hc,lg⟩ := mem_filter.mp hv
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp hc
  have il := lg i (by simp)
  have jl := lg j (by simp)
  rw [weight,prod_pair ne]
  refine (mul_le_of_le_one_right (mass_positive (by omega : 0 < i)).le
    (mass_le_one (by omega : 0 < j))).trans ?_
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    GridMass.mass_cap (by positivity : 0 < 200*d) il.le

theorem several (hd : 100000 ≤ d) (a : Abundant ε d V) : 3 ≤ V.card := by
  have p : 0 < d := by omega
  have t := (a.2.2.2.trans (sum_le_sum
    (fun _ hv => pair_weight p hv)))
  rw [sum_const,nsmul_eq_mul,←div_eq_mul_inv,le_div_iff₀ (by positivity)] at t
  have e : (100000:ℝ) ≤ d := by exact_mod_cast hd
  have z : (3:ℝ) ≤ (pairs d V).card := by linarith only [t,e]
  exact (show 3 ≤ (pairs d V).card by exact_mod_cast z).trans (card_filter_le _ _)

namespace Large
variable (h : Large d n)
include h

theorem room (g : Good d V) (hv : v ∈ pairs d V) (hi : i ∈ v) :
    3*n^(300*d-1)+1 ≤ ∑ p ∈ kept (600*d) n i, cap n d (d^3) v p := by
  obtain ⟨mem,sz,_⟩ := mem_filter.mp hv
  obtain ⟨il,iu,_⟩ := g.separated v mem i hi
  have e := (h.axis (by omega) (by omega) (g.split_bounds mem hi).1).1
  simp only [splitExp,sz,ite_true] at e
  exact axis_room (by have := h.pos; omega) h.npos ((h.ample (by omega) (by omega)).trans_le e)

theorem overhead_bound (g : Good d V) (e : (d:ℝ)⁻¹ ≤ ε/8) :
    7+(V.card:ℝ)*2 ≤ ε*n := by
  have l : d*(7+V.card*2) ≤ n := (Nat.mul_le_mul_left d
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (few g)) _)).trans h.overhead
  have w : 7+(V.card:ℝ)*2 ≤ (d:ℝ)⁻¹*n := by
    rw [←div_eq_inv_mul,le_div_iff₀ h.rpos,mul_comm]
    exact_mod_cast l
  exact w.trans (mul_le_mul_of_nonneg_right
    (by linarith only [e,show 0 ≤ (d:ℝ)⁻¹ by positivity]) (Nat.cast_nonneg _))

theorem window (a : Abundant (ε/4) d V) (e : (d:ℝ)⁻¹ ≤ ε/8) :
    Window n d (d^3) V (kept (600*d) n) ε := by
  obtain ⟨g,lo,up,bulk⟩ := a
  obtain ⟨l,r⟩ := h.family g (Subset.rfl : V ⊆ V)
  have p := h.rpos
  have q : 0 ≤ ε := by linarith only [e,show 0 ≤ (d:ℝ)⁻¹ by positivity]
  have z : 0 < (n:ℝ)^(600*d) := by have := h.npos; positivity
  refine ⟨?_,?_,?_,?_,fun _ hv _ hi => h.room g hv hi,h.overhead_bound g e⟩
  · rw [Nat.cast_pow,←le_div_iff₀ z]
    have w : (∑ v ∈ V, weight v) ≤ 1 := by linarith only [up,log_two_lower]
    have y := mul_le_of_le_one_right (show 0 ≤ (d:ℝ)⁻¹ by positivity) w
    linarith only [y,e,l,lo,q]
  · rw [Nat.cast_pow,←div_le_iff₀ z]
    exact r.trans (up.trans (le_add_of_nonneg_right q))
  · rw [Nat.cast_pow,show (n:ℝ)^(600*d)/200000 = (1/200000)*(n:ℝ)^(600*d) by ring,
      ←le_div_iff₀ z]
    have y : (d:ℝ)⁻¹ ≤ 1/2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 2 ≤ d from le_trans (by decide) h.ge))
    refine le_trans ?_ (h.family g (filter_subset _ _ : pairs d V ⊆ V)).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bulk (by linarith only [y]))
    linarith only [y]
  · intro w hw
    rw [Nat.cast_pow,←div_le_iff₀ z]
    refine (h.single g (mem_filter.mp hw).1).2.trans ((pair_weight h.pos hw).trans ?_)
    exact (inv_anti₀ p (by linarith only [p] : (d:ℝ) ≤ 200*d)).trans e

theorem supply (a : Abundant (ε/4) d V) (e : (d:ℝ)⁻¹ ≤ ε/8) :
    Supply n d (d^3) V (kept (600*d) n) (baseSize (600*d) n) ε := by
  refine ⟨a.1,several h.ge a,few a.1,h.kept_sub,?_,?_,h.window a e⟩
  · intro i hi
    obtain ⟨l,r,_⟩ := a.1.range hi
    exact h.grid (by omega) (by omega)
  · intro i hi
    obtain ⟨l,r,_⟩ := a.1.range hi
    exact h.average (by omega) (by omega)

end Large

theorem supply : ∀ᶠ u in atTop, ∀ n : ℕ, floorN u ≤ n →
    ∃ V F m, Supply n (D u) (b u) V F m (eps u) := by
  filter_upwards [D_large,deck_exists] with u hu he
  intro n hn
  obtain ⟨e,V,a⟩ := he
  exact ⟨V,_,_,(show Large (D u) n from ⟨hu,hn⟩).supply a e⟩

end
end Erdos1189.Dense.Km
