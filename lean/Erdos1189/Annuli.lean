import Erdos1189.ScaleSandwich
/-! Passage from one annulus to all radii. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology
variable {F G : ℝ → ℕ → ℝ} {a b d e l u q c : ℝ}
def diff (F : ℝ → ℕ → ℝ) (q : ℝ) (c : ℝ) (n : ℕ) := F c n - F (c*q) n

theorem annuli (h : Between F 0 b) (p : 0 < q) (t : q < 1)
    (s : Between (diff F q) (l*(1-q^2)) (u*(1-q^2))) : Between F l u := by
  let A (i : ℕ) := l*(1-(q^2)^i)
  let B (i : ℕ) := u*(1-(q^2)^i) + b*(q^2)^i
  have y (i : ℕ) : Between F (A i) (B i) := by
    induction i with
    | zero => simpa [A,B] using h
    | succ i ih =>
      have g := s.add (ih.scale p)
      rw [show A (i+1) = l*(1-q^2) + A i*q^2 by unfold A; rw [pow_succ]; ring,
        show B (i+1) = u*(1-q^2) + B i*q^2 by unfold B; rw [pow_succ]; ring]
      simpa only [diff,sub_add_cancel] using g
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) (by nlinarith : q^2 < 1)
  apply Between.limit y
  · simpa only [sub_zero,mul_one] using
      (tendsto_const_nhds (x:=(1:ℝ)) |>.sub z).const_mul l
  · simpa only [sub_zero,mul_one,mul_zero,add_zero] using
      ((tendsto_const_nhds (x:=(1:ℝ)) |>.sub z).const_mul u).add (z.const_mul b)

def shrink (n : ℕ) := ((n:ℝ)+1) / (n+2)

theorem shrink_pos (n : ℕ) : 0 < shrink n := by unfold shrink; positivity
theorem shrink_lt (n : ℕ) : shrink n < 1 := by
  rw [shrink,div_lt_one (by positivity)]
  linarith

theorem shrink_top : Tendsto shrink atTop (𝓝 1) := by
  have y : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  have f : shrink = fun n : ℕ => 1 - ((n:ℝ)+2)⁻¹ := by
    funext n
    unfold shrink
    field_simp
    ring
  rw [f]
  simpa only [sub_zero,Pi.inv_apply] using (tendsto_const_nhds (x:=(1:ℝ))).sub y.inv_tendsto_atTop

end
end Erdos1189.Refined
