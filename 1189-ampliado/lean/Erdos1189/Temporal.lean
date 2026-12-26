import Erdos1189.Separation
/-! Doubling the trapezoidal area gives the quadratic functional in
the optimal order. Each inversion contributes a nonnegative correction. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {u w r : ℕ → ℝ} {K : ℝ}

def income (n : ℕ) (u : ℕ → ℝ) := ∑ i ∈ range n, u i

def baseline (K : ℝ) (n : ℕ) (w u : ℕ → ℝ) :=
  (∑ i ∈ range n, w i * income i u) + (K - income n w) * income n u

def twice (K : ℝ) (n : ℕ) (w u : ℕ → ℝ) :=
  2 * baseline K n w u + ∑ i ∈ range n, w i * u i

theorem twice_step (K : ℝ) (n : ℕ) (w u : ℕ → ℝ) :
    twice K (n+1) w u = twice K n w u +
      (w n + 2 * (K - income (n+1) w)) * u n := by
  unfold twice baseline income
  simp only [sum_range_succ]
  ring

theorem bid_next (K : ℝ) (n : ℕ) (w r : ℕ → ℝ) :
    bid K (range (n+1)) w r =
      bid K (range n) w r + (w n + 2 * (K - income (n+1) w)) * (w n * r n) +
        2 * ∑ j ∈ range n, w n * w j * (max (r n) (r j) - r j) := by
  let : DecidableEq ℕ := Classical.typeDecidableEq ℕ
  have t : range (n+1) = insert n (range n) := by ext; simp; omega
  rw [income,t]
  exact bid_step notMem_range_self _ _ _

theorem twice_le (h : ∀ i < n, 0 ≤ w i) (v : ∀ i < n, u i = w i * r i) (K : ℝ) :
    twice K n w u ≤ bid K (range n) w r := by
  induction n with
  | zero => simp [twice,baseline,income,bid,mass,cross]
  | succ n ih =>
    rw [twice_step, v _ (Nat.lt_succ_self _),bid_next]
    refine (add_le_add (ih (fun i a => h _ (by omega)) (fun i a => v _ (by omega)))
      (le_refl _)).trans (le_add_of_nonneg_right ?_)
    · refine mul_nonneg (by norm_num) (sum_nonneg fun j m => ?_)
      exact mul_nonneg (mul_nonneg (h _ (by omega)) (h _ (Nat.lt_succ_of_lt (mem_range.mp m))))
        (sub_nonneg.mpr (le_max_right _ _))

theorem twice_eq (v : ∀ i < n, u i = w i * r i)
    (t : ∀ i j, i < j → j < n → r j ≤ r i) (K : ℝ) :
    twice K n w u = bid K (range n) w r := by
  induction n with
  | zero => simp [twice,baseline,income,bid,mass,cross]
  | succ n ih =>
    have e : ∑ j ∈ range n, w n * w j * (max (r n) (r j) - r j) = 0 := by
      refine sum_eq_zero fun j m => ?_
      rw [max_eq_right (t _ _ (mem_range.mp m) (by omega)),sub_self,mul_zero]
    rw [twice_step, v _ (Nat.lt_succ_self _),bid_next,
      e,mul_zero,add_zero,ih (fun i h => v i (by omega)) (fun i j a b => t i j a (by omega))]

end
end Erdos1189.Refined
