import Erdos1189.Truncated
/-! Unused capacity and any below-threshold weights incur a joint loss. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {A B : Finset I} {w r : I → ℝ} {K a b e : ℝ} {i j : I}
def useful (A : Finset I) (r : I → ℝ) (t : ℝ) := A.filter fun i => t ≤ r i

theorem liability_ge (w0 : ∀ i ∈ A, 0 ≤ w i) (s : ∑ i ∈ A, w i ≤ K)
    (t : b ≤ a) (r : I → ℝ) :
    b * (K - ∑ i ∈ useful A r (a-b), w i)^2 ≤ liability K a A w r := by
  let G := useful A r (a-b)
  let H := A \ G
  have sub : G ⊆ A := filter_subset _ _
  have subH : H ⊆ A := sdiff_subset
  have h (i) (m : i ∈ H) : b ≤ debt a r i := by
    obtain ⟨x,n⟩ := mem_sdiff.mp m
    have e : ¬ a - b ≤ r i := fun z => n (mem_filter.mpr ⟨x,z⟩)
    exact le_trans (by linarith : b ≤ a - r i) (le_max_left _ _)
  have f : (∑ i ∈ H, w i) * b ≤ mass A w (debt a r) := by
    rw [sum_mul]
    exact (sum_le_sum (s:=H) fun i m => mul_le_mul_of_nonneg_left (h i m) (w0 i (subH m))).trans
      (sum_le_sum_of_subset_of_nonneg subH fun i m _ => mul_nonneg (w0 i m) (le_max_right _ _))
  let F (i j : I) := w i * w j * min (debt a r i) (debt a r j)
  have fp (i) (m : i ∈ A) (j) (n : j ∈ A) : 0 ≤ F i j :=
    mul_nonneg (mul_nonneg (w0 i m) (w0 j n)) (le_min (le_max_right _ _) (le_max_right _ _))
  have g : (∑ i ∈ H, w i)^2 * b ≤ ∑ i ∈ A, ∑ j ∈ A, F i j := by
    rw [sq,sum_mul_sum,sum_mul]
    refine le_trans (b:=∑ i ∈ H, ∑ j ∈ A, F i j) (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg subH fun i m _ => sum_nonneg (fp i m))
    intro i m
    rw [sum_mul]
    exact (sum_le_sum (s:=H) fun j n => mul_le_mul_of_nonneg_left (le_min (h i m) (h j n))
      (mul_nonneg (w0 i (subH m)) (w0 j (subH n)))).trans
      (sum_le_sum_of_subset_of_nonneg subH fun j n _ => fp i (subH m) j n)
  have d : K - ∑ i ∈ G, w i = K - (∑ i ∈ A, w i) + ∑ i ∈ H, w i := by
    linarith only [show (∑ i ∈ H, w i) + ∑ i ∈ G, w i = ∑ i ∈ A, w i from sum_sdiff sub]
  change b * (K - ∑ i ∈ G, w i)^2 ≤ _
  rw [d]
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_of_nonneg_right t (sq_nonneg _))
    (mul_le_mul_of_nonneg_left f (mul_nonneg (by norm_num) (sub_nonneg.mpr s)))) g)
  apply le_of_eq
  ring

end
end Erdos1189.Refined
