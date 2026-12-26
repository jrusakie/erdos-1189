import Erdos1189.Quadratic
/-! Exact quadratic loss at a price a. No restriction on ties. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {A B : Finset I} {w r : I → ℝ} {K a b e : ℝ} {i j : I}
def excess (a : ℝ) (r : I → ℝ) (i : I) := max (r i - a) 0

def debt (a : ℝ) (r : I → ℝ) (i : I) := max (a - r i) 0

def liability (K a : ℝ) (A : Finset I) (w r : I → ℝ) :=
  a * (K - ∑ i ∈ A, w i)^2 + 2 * (K - ∑ i ∈ A, w i) * mass A w (debt a r) +
    ∑ i ∈ A, ∑ j ∈ A, w i * w j * min (debt a r i) (debt a r j)

def surface (K a : ℝ) (A : Finset I) (w r : I → ℝ) :=
  a * K^2 + bid K A w (excess a r)

theorem split_one (r : I → ℝ) (a : ℝ) (i : I) : r i = a + excess a r i - debt a r i := by
  unfold excess debt
  rcases le_total a (r i) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring

theorem split_pair (r : I → ℝ) (a : ℝ) (i j : I) :
    max (r i) (r j) = a + max (excess a r i) (excess a r j) -
    min (debt a r i) (debt a r j) := by
  have u {i j : I} (h : r i ≤ r j) :
      excess a r i ≤ excess a r j ∧ debt a r j ≤ debt a r i :=
    ⟨max_le_max (sub_le_sub_right h a) le_rfl, max_le_max (sub_le_sub_left h a) le_rfl⟩
  rcases le_total (r i) (r j) with h|h
  · rw [max_eq_right h,max_eq_right (u h).1,min_eq_right (u h).2]
    exact split_one _ _ _
  · rw [max_eq_left h,max_eq_left (u h).1,min_eq_left (u h).2]
    exact split_one _ _ _

theorem split_bid (K a : ℝ) (A : Finset I) (w r : I → ℝ) :
    bid K A w r = surface K a A w r - liability K a A w r := by
  have m : mass A w r = (∑ i ∈ A, w i) * a + mass A w (excess a r) - mass A w (debt a r) := by
    unfold mass
    rw [sum_mul,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [←mul_add,←mul_sub,←split_one]
  have z : cross A A w r = (∑ i ∈ A, w i) * (∑ i ∈ A, w i) * a +
      cross A A w (excess a r) - ∑ i ∈ A, ∑ j ∈ A, w i * w j * min (debt a r i) (debt a r j) := by
    unfold cross
    rw [sum_mul_sum, sum_mul,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [←mul_add,←mul_sub,←split_pair]
  unfold surface bid liability
  rw [z,m]
  ring

end
end Erdos1189.Refined
