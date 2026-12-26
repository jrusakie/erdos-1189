import Erdos1189.DmToll

namespace Erdos1189.Dense.GridMass
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b d i j k m n p q x B D K : ℕ} {u v w : BandSet}

/-! Average the five alternatives, keeping the grid fixed. -/

def tallBound (K : ℕ) (G : BandSet) (f : ℕ → ℝ) :=
  ((11/10:ℝ)^K)⁻¹ * exp (∑ i ∈ G, (1/10:ℝ) * f i)

def bill (B D K : ℕ) (f l : ℕ → ℝ) :=
  (∑ v ∈ deck B D, ∏ i ∈ v, f i) +
  (∑ i ∈ warnings B D, f i) +
  (∑ i ∈ grid B D, ∑ j ∈ nextTo K i, f i * f j) +
  tallBound K (grid B D) f +
  rate D K * ((edge D:ℝ) - ∑ i ∈ grid B D, (i:ℝ) * l i)

theorem avg_near (t : 0 < n) (y : 0 < x) (G : BandSet) (K : ℕ) :
    avg x (fun a => ∑ i ∈ G, ∑ j ∈ nextTo K i, coin (Hits n a {i,j})) ≤
      ∑ i ∈ G, ∑ j ∈ nextTo K i, fee n i * fee n j := by
  rw [avg_sum]
  refine sum_le_sum fun i _ => ?_
  rw [avg_sum]
  refine sum_le_sum fun j m => ?_
  have e : i ≠ j := (show i < j from (mem_Ico.mp m).1).ne
  exact (avg_hits t y {i,j}).trans_eq (by simp [price,e])

theorem avg_toll (t : 0 < n) (y : 0 < x) (B D K : ℕ) :
    avg x (toll B D K n) ≤ bill B D K (fee n) (lower n x) := by
  unfold toll bill
  rw [avg_add,avg_add,avg_add,avg_add,avg_mul,avg_sum,avg_sum]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (sum_le_sum (fun v _ => avg_hits t y v)) (sum_le_sum fun i _ => avg_one t y i))
      (avg_near t y (grid B D) K)) (avg_tall t y (grid B D) K))
        (mul_le_mul_of_nonneg_left (avg_missing y n D (grid B D)) (rate_nn D K))

theorem average_bound (t : 1 < n) (B D K : ℕ) :
    ((smooth (n^(600*D))).card:ℝ) / (n^(600*D):ℕ) ≤
      bill B D K (fee n) (lower n (n^(600*D))) := by
  have y : 0 < n^(600*D) := pow_pos (Nat.zero_lt_of_lt t) _
  exact ((avg_coin (n^(600*D)) (fun a => ∀ p : ℕ, Nat.Prime p → p ∣ a → p^2 ≤ n^(600*D))).ge).trans
    ((avg_mono (fun _ m => charge_row B D K t m)).trans (avg_toll (Nat.zero_lt_of_lt t) y B D K))

end
end Erdos1189.Dense.GridMass
