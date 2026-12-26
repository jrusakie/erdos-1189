import Erdos1189.KmKept

/-! A multiplicative comparison, valid for every subfamily of the deck.
No factor depending on the cardinality of the deck is lost in summation. -/
namespace Erdos1189.Dense.Km.Large
open Finset Filter Real Early
open scoped Classical
noncomputable section

variable {d n : ℕ} {V W : Pattern} {v : BandSet} (h : Large d n)
include h

theorem retain {j : ℕ} (hj : j ≤ 600*d) :
    1-(d:ℝ)⁻¹ ≤ (1-4*delta d)^j := by
  have p := h.rpos
  have t : 0 ≤ 4*delta d := mul_nonneg (by norm_num) (delta_nn _)
  refine le_trans ?_ (bernoulli t (by linarith only [h.delta_small]) _)
  refine sub_le_sub_left ?_ 1
  have b : (j:ℝ) ≤ 600*d := by exact_mod_cast hj
  have l : (2400:ℝ) ≤ d := by exact_mod_cast (show 2400 ≤ d from le_trans (by decide) h.ge)
  refine (mul_le_mul_of_nonneg_right b t).trans ?_
  rw [delta,←mul_assoc,←div_eq_mul_inv,←one_div,div_le_div_iff₀ (by positivity) p]
  linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg (d:ℝ))]

theorem single (gd : Good d V) (hv : v ∈ V) :
    (1-(d:ℝ)⁻¹)*weight v ≤
      ((∏ i ∈ v, ∑ p ∈ kept (600*d) n i, cap n d (d^3) v p : ℕ):ℝ)/(n:ℝ)^(600*d) ∧
    ((∏ i ∈ v, ∑ p ∈ kept (600*d) n i, cap n d (d^3) v p : ℕ):ℝ)/(n:ℝ)^(600*d) ≤
      weight v := by
  let f (i : ℕ) :=
    ((∑ p ∈ kept (600*d) n i, cap n d (d^3) v p : ℕ):ℝ)/(n:ℝ)^(splitExp d v i)
  have e (i : ℕ) (hi : i ∈ v) : (1-4*delta d)*mass i ≤ f i ∧ f i ≤ mass i := by
    obtain ⟨il,iu,_⟩ := gd.separated v hv i hi
    exact h.axis (by omega) (by omega) (gd.split_bounds hv hi).1
  have w (i : ℕ) (hi : i ∈ v) : 0 ≤ mass i :=
    (mass_positive (by have := (gd.separated v hv i hi).1; omega : 0 < i)).le
  have a : ∏ i ∈ v, f i =
      ((∏ i ∈ v, ∑ p ∈ kept (600*d) n i, cap n d (d^3) v p : ℕ):ℝ)/(n:ℝ)^(600*d) := by
    unfold f
    rw [prod_div_distrib,←Nat.cast_prod,prod_pow_eq_pow_sum,gd.split_sum hv]
  rw [←a]
  constructor
  · have u : 0 ≤ 1-4*delta d := by linarith only [h.delta_small]
    have r := Finset.prod_le_prod₀ (fun i hi => mul_nonneg u (w i hi)) (fun i hi => (e i hi).1)
    rw [prod_mul_distrib,prod_const] at r
    have sz : v.card ≤ 600*d := by have := gd.residual v hv; omega
    exact (mul_le_mul_of_nonneg_right (h.retain sz) (prod_nonneg w)).trans r
  · exact Finset.prod_le_prod₀ (fun _ _ => by unfold f; positivity) (fun i hi => (e i hi).2)

theorem family (gd : Good d V) (hw : W ⊆ V) :
    (1-(d:ℝ)⁻¹)*(∑ v ∈ W, weight v) ≤
      ((∑ v ∈ W, ∏ i ∈ v, ∑ p ∈ kept (600*d) n i, cap n d (d^3) v p : ℕ):ℝ)/(n:ℝ)^(600*d) ∧
    ((∑ v ∈ W, ∏ i ∈ v, ∑ p ∈ kept (600*d) n i, cap n d (d^3) v p : ℕ):ℝ)/(n:ℝ)^(600*d) ≤
      ∑ v ∈ W, weight v := by
  rw [mul_sum,Nat.cast_sum,sum_div]
  exact ⟨sum_le_sum (fun _ hv => (h.single gd (hw hv)).1),
    sum_le_sum (fun _ hv => (h.single gd (hw hv)).2)⟩

end
end Erdos1189.Dense.Km.Large
