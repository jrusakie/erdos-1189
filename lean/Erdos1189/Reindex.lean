import Erdos1189.Temporal
/-! Transferring prices between lists of observations and finite sets of items. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} [DecidableEq J] {S : Finset I} {f : I → J} {w r : J → ℝ} {a b K : ℝ}

theorem bid_image (h : Set.InjOn f (↑S)) (w r : J → ℝ) (K : ℝ) :
    bid K (S.image f) w r = bid K S (w ∘ f) (r ∘ f) := by
  unfold bid cross mass
  simp only [Function.comp_apply,sum_image h]

theorem useful_image (h : Set.InjOn f (↑S)) (w r : J → ℝ) (a : ℝ) :
    ∑ i ∈ useful (S.image f) r a, w i = ∑ i ∈ useful S (r ∘ f) a, (w ∘ f) i := by
  have t : Set.InjOn f (↑(S.filter (fun i => a ≤ r (f i)))) :=
    h.mono (coe_subset.mpr (filter_subset _ _))
  rw [useful,useful,filter_image,sum_image t]
  rfl

theorem order_bound {n : ℕ} {f : ℕ → J} {A : Finset J} {u : ℕ → ℝ}
    (h : Set.InjOn f (↑(range n))) (v : ∀ i < n, u i = w (f i) * r (f i))
    (p : ∀ i < n, 0 ≤ w (f i)) (s : income n (w ∘ f) ≤ K)
    (w0 : ∀ i ∈ A, 0 ≤ w i) (t : ∑ i ∈ A, w i ≤ K)
    (l : b ≤ a) (high : ∀ i < n, a < r (f i) → f i ∈ A) :
    twice K n (w ∘ f) u + b * (K - ∑ i ∈ useful (range n) (r ∘ f) (a-b), w (f i))^2 ≤
      surface K a A w r := by
  have hn : ∀ j ∈ (range n).image f, 0 ≤ w j := by
    rintro j m
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact p _ (mem_range.mp u)
  have f1 : ∑ j ∈ (range n).image f, w j ≤ K := by
    rw [sum_image h]
    exact s
  have q : ∀ j ∈ (range n).image f, a < r j → j ∈ A := by
    intro j m
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact high _ (mem_range.mp u)
  have g := separation r hn f1 w0 t l q
  rw [bid_image h,useful_image h] at g
  exact (add_le_add (twice_le (w:=w ∘ f) (r:=r ∘ f) p v K) (le_refl _)).trans g

theorem ordered {n : ℕ} {f : ℕ → J} {u : ℕ → ℝ}
    (h : Set.InjOn f (↑(range n))) (v : ∀ i < n, u i = w (f i) * r (f i))
    (p : ∀ i < n, a ≤ r (f i)) (t : ∀ i j, i < j → j < n → r (f j) ≤ r (f i)) (K : ℝ) :
    surface K a ((range n).image f) w r =
      twice K n (w ∘ f) u + a * (K - income n (w ∘ f))^2 := by
  have b : ∀ j ∈ (range n).image f, a ≤ r j := by
    intro j m
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact p _ (mem_range.mp u)
  rw [at_price b,bid_image h,twice_eq (w:=w ∘ f) (r:=r ∘ f) v t,sum_image h]
  rfl

end
end Erdos1189.Refined
