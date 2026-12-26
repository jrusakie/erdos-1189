import Erdos1189.TailBand
import Mathlib.Analysis.Normed.Group.Tannery
/-! Passage to all digit indices with an explicit n^(-3/2) majorant. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
theorem tail_positive (t : ℕ) : 0 < tailUnit t := by unfold tailUnit; positivity

theorem summable_tail : Summable tailUnit := by
  have g : Summable (fun n : ℕ => (n:ℝ)^(-(3:ℝ)/2)) := Real.summable_nat_rpow.mpr (by norm_num)
  refine ((summable_nat_add_iff 1).mpr g).congr ?_
  intro n
  show ((↑(n+1):ℝ)^(-(3:ℝ)/2)) = _
  rw [Nat.cast_add,Nat.cast_one,show -(3:ℝ)/2 = (1:ℝ)/2 - (2:ℕ) by norm_num,
    Real.rpow_sub (by positivity),Real.rpow_natCast,←Real.sqrt_eq_rpow]
  rfl

theorem tail_uniform (v : 0 < a) :
    ∃ B, 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ t, wall (a * X k) t / k ≤ B * tailUnit t := by
  obtain ⟨C,p,h⟩ := wall_bound
  refine ⟨4*a^2*C,by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    (Count1189.logscale v).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/4 < 1/2))]
    with k u s
  intro t
  have v1 := Real.log_pos u
  have e := (lt_div_iff₀ v1).mp s
  have g := mul_pos v (scales u).1
  have j := h _ g t
  rw [mul_pow,show X k ^ 2 = (k:ℝ)*Real.log k from Real.sq_sqrt (by positivity)] at j
  apply (div_le_iff₀ (by linarith : 0 < (k:ℝ))).mpr
  apply le_of_mul_le_mul_right _ v1
  have m := mul_le_mul_of_nonneg_left e.le (wall_nonneg g.le t)
  linarith only [m,j]

theorem dominated (v : 0 < a) {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (l : ∀ t, Tendsto (fun k => f k t) atTop (𝓝 (g t)))
    (s : ∀ᶠ k in atTop, ∀ t, |f k t| ≤ wall (a * X k) t / k) :
    Tendsto (fun k => ∑' t, f k t) atTop (𝓝 (∑' t, g t)) := by
  obtain ⟨B,_,p⟩ := tail_uniform v
  apply tendsto_tsum_of_dominated_convergence (summable_tail.mul_left B) l
  filter_upwards [s,p] with k x y
  intro t
  rw [Real.norm_eq_abs]
  exact (x t).trans (y t)

end
end Erdos1189.Refined
