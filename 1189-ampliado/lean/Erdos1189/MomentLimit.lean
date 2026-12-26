import Erdos1189.Moment
/-! The logarithmic moment is half the cost asymptotically. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
theorem initial_M : Between normM 0 2 := by
  apply between_of_bounds
  intro c v
  refine ⟨fun _ => 0,fun k => c * frequency c k,by simp,?_,?_⟩
  · convert (pi_limit v.le).const_mul c using 2
    ring
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with k l
  obtain ⟨x,y,h,_⟩ := scales l
  refine ⟨div_nonneg (M_nonneg (mul_pos v x).le) (Nat.cast_nonneg _),?_⟩
  rw [normM,frequency,←h]
  refine (div_le_div_of_nonneg_right (M_le (mul_pos v x).le) (by positivity : 0 ≤ X k*Y k)).trans ?_
  apply le_of_eq
  field_simp

theorem upper_slope (v : 0 < q) :
    (1-q^2)/2 ≤ Real.log (1/q) ∧ Real.log (1/q) ≤ (1-q^2)/(2*q^2) := by
  have g := Real.log_le_sub_one_of_pos (pow_pos v 2)
  have f := Real.log_le_sub_one_of_pos (pow_pos (one_div_pos.mpr v) 2)
  rw [Real.log_pow] at g
  rw [Real.log_pow,one_div_pow] at f
  rw [one_div,Real.log_inv]
  rw [one_div,Real.log_inv,div_sub_one (by positivity)] at f
  norm_num at g f
  constructor
  · linarith
  rw [mul_comm (2:ℝ),←div_div]
  linarith

theorem difference_M (v : 0 < q) (l : q < 1) :
    Between (diff normM q) (q^2/2*(1-q^2)) (1/(2*q^2)*(1-q^2)) := by
  apply between_of_bounds
  intro c r
  let f (z t : ℝ) (k : ℕ) := ratio z k * t
  refine ⟨f (c*q) ((1-q^2)/2),f c ((1-q^2)/(2*q^2)),?_,?_,?_⟩
  · convert (H_limit (mul_pos r v)).mul_const ((1-q^2)/2) using 2
    ring
  · convert (H_limit r).mul_const ((1-q^2)/(2*q^2)) using 2
    ring
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with k t
  have x := (scales t).1
  have z := M_diff (a:=c*X k) (b:=c*q*X k) (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right r.le l.le) x.le)
  rw [show c * X k / (c*q*X k) = 1/q by field_simp] at z
  have w := (mul_le_mul_of_nonneg_left (upper_slope v).1 (H_nonneg _)).trans z.1
  have e := z.2.trans (mul_le_mul_of_nonneg_left (upper_slope v).2 (H_nonneg _))
  unfold diff normM f ratio
  rw [←sub_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact ⟨div_le_div_of_nonneg_right w (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right e (Nat.cast_nonneg _)⟩

theorem M_limit (v : 0 < c) : Tendsto (normM c) atTop (𝓝 (1/2*c^2)) := by
  have g (i) := annuli initial_M (shrink_pos i) (shrink_lt i) (difference_M (shrink_pos i) (shrink_lt i))
  have p := shrink_top.pow 2
  have u := (tendsto_const_nhds (x:=(1:ℝ))).div (p.const_mul 2) (by norm_num)
  have l := p.div_const 2
  norm_num at u l
  exact (Between.limit g l u).result v

end
end Erdos1189.Refined
