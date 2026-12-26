import Erdos1189.Liability
/-! A bound valid for every order. The loss is quadratic in the gap
between full capacity and the weight of the useful items. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {A B : Finset I} {w r : I → ℝ} {K a b e : ℝ} {i j : I}
theorem bid_restrict (s : A ⊆ B) (u : ∀ i ∈ B, 0 ≤ r i)
    (miss : ∀ i ∈ B, i ∉ A → r i = 0) (K : ℝ) (w : I → ℝ) :
    bid K B w r = bid K A w r := by
  revert u miss
  refine up (P:=fun D => (∀ i ∈ D, 0 ≤ r i) → (∀ i ∈ D, i ∉ A → r i = 0) →
    bid K D w r = bid K A w r) s (fun _ _ => rfl) ?_
  intro i D m z ih u miss
  have v : ∀ j ∈ D, 0 ≤ r j := fun j b => u _ (mem_insert_of_mem b)
  rw [bid_zero z (miss _ (mem_insert_self _ _) (fun q => z (m q))) v]
  exact ih v (fun j b => miss _ (mem_insert_of_mem b))

theorem surface_mono (r : I → ℝ) (a : ℝ)
    (w0 : ∀ i ∈ B, 0 ≤ w i) (t : ∑ i ∈ B, w i ≤ K)
    (high : ∀ i ∈ A, a < r i → i ∈ B) :
    surface K a A w r ≤ surface K a B w r := by
  have ht := bid_restrict (show A ∩ B ⊆ A from inter_subset_left)
    (r:=excess a r) (fun i _ => le_max_right _ _) (fun i m n =>
    max_eq_right (sub_nonpos.mpr (le_of_not_gt fun q => n (mem_inter.mpr ⟨m,high i m q⟩)))) K w
  unfold surface
  rw [ht]
  exact add_le_add (le_refl _) (bid_mono inter_subset_right w0 (fun _ _ => le_max_right _ _) t)

theorem at_price (u : ∀ i ∈ A, a ≤ r i) (K : ℝ) (w : I → ℝ) :
    surface K a A w r = bid K A w r + a * (K - ∑ i ∈ A, w i)^2 := by
  have e (i) (m : i ∈ A) : debt a r i = 0 := max_eq_right (sub_nonpos.mpr (u i m))
  have g : mass A w (debt a r) = 0 :=
    sum_eq_zero fun i m => by rw [e i m,mul_zero]
  have z : ∑ i ∈ A, ∑ j ∈ A, w i * w j * min (debt a r i) (debt a r j) = 0 :=
    sum_eq_zero fun i m => sum_eq_zero fun j n => by rw [e i m,e j n,min_self,mul_zero]
  rw [split_bid K a,liability,g,z]
  ring

theorem separation (r : I → ℝ)
    (u : ∀ i ∈ A, 0 ≤ w i) (s : ∑ i ∈ A, w i ≤ K)
    (w0 : ∀ i ∈ B, 0 ≤ w i) (t : ∑ i ∈ B, w i ≤ K)
    (p : b ≤ a) (high : ∀ i ∈ A, a < r i → i ∈ B) :
    bid K A w r + b * (K - ∑ i ∈ useful A r (a-b), w i)^2 ≤ surface K a B w r := by
  rw [split_bid K a]
  linarith only [surface_mono r a w0 t high,liability_ge u s p r]

end
end Erdos1189.Refined
