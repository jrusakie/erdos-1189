import Erdos1189.Prices
/-! Inversion for the reciprocal marginal efficiency. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
def root : ℝ := 1 / Real.sqrt bbmstTau

theorem root_pos : 0 < root := one_div_pos.mpr (Real.sqrt_pos.mpr bbmstTau_pos)

theorem root_eq : root^2 * bbmstTau = 1 := by
  rw [root,div_pow,one_pow,Real.sq_sqrt bbmstTau_pos.le,one_div,inv_mul_cancel₀ bbmstTau_pos.ne']

theorem inner (h : 0 < k) (v : 0 < d) (l : d < radius k) : basket d ⊆ selected k := by
  intro z m
  obtain ⟨p,e⟩ := (basket_mem v).mp m
  apply comes_all h p
  rw [←rev_radius]
  exact (one_div_lt_one_div_of_lt v l).trans_le e

theorem outer (h : 0 < k) : portfolio (greedy k) (crossing k) ⊆ basket (radius k) := by
  intro z m
  obtain ⟨i,u,rfl⟩ := mem_image.mp m
  have t := mem_range.mp u
  rw [←succ_span h] at t
  exact (basket_mem (radius_pos h)).mpr ⟨greedy_prime h (Nat.le_of_lt_succ t),
    (rev_radius k).le.trans (dominates h (Nat.le_of_lt_succ t))⟩

theorem small_cost (h : 0 < k) (v : 0 < d) (l : d < radius k) : expense d < k :=
  lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (inner h v l) fun _ _ _ => weight_nonneg _)
    (selected_small h)

theorem large_cost (h : 0 < k) (l : radius k ≤ d) : (k : ℝ) ≤ expense d := by
  have p := (outer h).trans (basket_mono (radius_pos h) l)
  have f : (k:ℝ) ≤ bill (greedy k) (crossing k) := by exact_mod_cast range_full k
  rw [←total_weight (greedy_injective (crossing_le k))] at f
  exact f.trans (sum_le_sum_of_subset_of_nonneg p fun _ _ _ => weight_nonneg _)

theorem post_lower (v : 0 < a) (t : a < root) : ∀ᶠ k : ℕ in atTop, a * X k < radius k := by
  have f : a^2 * bbmstTau < 1 := (mul_lt_mul_of_pos_right (by nlinarith : a^2 < root^2)
    bbmstTau_pos).trans_eq root_eq
  filter_upwards [eventually_gt_atTop 0,(expense_limit v).eventually (gt_mem_nhds f)] with k h q
  exact lt_of_not_ge fun l => ((div_lt_iff₀ (Nat.cast_pos.mpr h : (0:ℝ)<k)).mp q).not_ge
    ((one_mul _).le.trans (large_cost h l))

theorem post_upper (t : root < a) : ∀ᶠ k : ℕ in atTop, radius k ≤ a * X k := by
  have v := root_pos.trans t
  have f : 1 < a^2 * bbmstTau := root_eq.symm.trans_lt
    (mul_lt_mul_of_pos_right (by nlinarith [root_pos] : root^2 < a^2) bbmstTau_pos)
  filter_upwards [eventually_gt_atTop 1,(expense_limit v).eventually (lt_mem_nhds f)] with k h q
  have x := (scales (by exact_mod_cast h : (1:ℝ)<k)).1
  have b := (lt_div_iff₀ (by exact_mod_cast (show 0<k by omega) : (0:ℝ)<k)).mp q
  rw [one_mul] at b
  exact le_of_not_gt fun l => b.not_ge (small_cost (by omega) (mul_pos v x) l).le

theorem radius_limit :
    Tendsto (fun k : ℕ => radius k / X k) atTop (𝓝 root) := by
  apply tendsto_order.mpr
  constructor
  · intro l t
    obtain ⟨y,e,f⟩ := exists_between (max_lt t root_pos)
    filter_upwards [eventually_gt_atTop 1,post_lower (lt_of_le_of_lt (le_max_right _ _) e) f] with k h v
    exact (lt_of_le_of_lt (le_max_left _ _) e).trans
      ((lt_div_iff₀ (scales (by exact_mod_cast h : (1:ℝ)<k)).1).mpr v)
  · intro u t
    obtain ⟨y,e,f⟩ := exists_between t
    filter_upwards [eventually_gt_atTop 1,post_upper e] with k h v
    exact ((div_le_iff₀ (scales (by exact_mod_cast h : (1:ℝ)<k)).1).mpr v).trans_lt f

end
end Erdos1189.Refined
