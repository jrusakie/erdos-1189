import Erdos1189.PrimeBand
/-! Since X Y = k and pi(c X)/Y tends to 2c, the normalized cost
of the primes with p-1 at most c X tends to c squared. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
theorem annular_H (u : 0 ≤ a) (l : a ≤ b) :
    a * (((band b).card:ℝ) - (band a).card) ≤ H b - H a ∧
    H b - H a ≤ b * (((band b).card:ℝ) - (band a).card) := by
  have t := band_mono l
  have eq : H b - H a = ∑ p ∈ band b \ band a, width p := by
    exact sub_eq_of_eq_add (sum_sdiff t).symm
  have c : (((band b \ band a).card):ℝ) = ((band b).card:ℝ) - (band a).card := by
    rw [card_sdiff_of_subset t,Nat.cast_sub (card_le_card t)]
  rw [eq,←c,mul_comm a,mul_comm b,←nsmul_eq_mul,←nsmul_eq_mul,←sum_const,←sum_const]
  constructor
  · refine sum_le_sum fun p m => ?_
    obtain ⟨v,n⟩ := mem_sdiff.mp m
    exact le_of_not_ge fun r => n ((mem_band u).mpr ⟨((mem_band (u.trans l)).mp v).1,r⟩)
  · exact sum_le_sum fun p m => ((mem_band (u.trans l)).mp (mem_sdiff.mp m).1).2

theorem initial_H : Between ratio 0 2 := by
  apply between_of_bounds
  intro c v
  refine ⟨fun _ => 0,fun k => c * frequency c k,by simp,?_,?_⟩
  · convert (pi_limit v.le).const_mul c using 2
    ring
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with k l
  obtain ⟨x,y,h,_⟩ := scales l
  refine ⟨div_nonneg (H_nonneg _) (Nat.cast_nonneg _),?_⟩
  rw [ratio,frequency,←h]
  refine (div_le_div_of_nonneg_right (H_le (mul_pos v x).le) (by positivity : 0 ≤ X k*Y k)).trans ?_
  apply le_of_eq
  field_simp

theorem difference_H (v : 0 < q) (l : q < 1) :
    Between (diff ratio q) (2*q/(1+q)*(1-q^2)) (2/(1+q)*(1-q^2)) := by
  apply between_of_bounds
  intro c r
  let f (z : ℝ) (k : ℕ) := z * (frequency c k - frequency (c*q) k)
  have s := (pi_limit r.le).sub (pi_limit (mul_pos r v).le)
  refine ⟨f (c*q),f c,?_,?_,?_⟩
  · convert s.const_mul (c*q) using 2
    field_simp
    ring
  · convert s.const_mul c using 2
    field_simp
    ring
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with k t
  obtain ⟨x,y,h,_⟩ := scales t
  have b := annular_H (a:=c*q*X k) (b:=c*X k) (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right r.le l.le) x.le)
  have e (z : ℝ) : f z k =
      z * X k * (((band (c*X k)).card:ℝ)-(band (c*q*X k)).card) / k := by
    unfold f frequency
    rw [←h]
    field_simp
  rw [diff,ratio,ratio,←sub_div,e,e]
  exact ⟨div_le_div_of_nonneg_right b.1 (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right b.2 (Nat.cast_nonneg _)⟩

theorem H_limit (v : 0 < c) : Tendsto (ratio c) atTop (𝓝 (c^2)) := by
  have g (i) := annuli initial_H (shrink_pos i) (shrink_lt i) (difference_H (shrink_pos i) (shrink_lt i))
  have p := (tendsto_const_nhds (x:=(1:ℝ))).add shrink_top
  have u := (tendsto_const_nhds (x:=(2:ℝ))).div p (by norm_num)
  have l := (shrink_top.const_mul 2).div p (by norm_num)
  norm_num at u l
  simpa only [one_mul] using (Between.limit g l u).result v

end
end Erdos1189.Refined
