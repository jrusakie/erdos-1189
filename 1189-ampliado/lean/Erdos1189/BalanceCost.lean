import Erdos1189.Shortened
/-! An area identity and the price of dropping the last complete item. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
def paidOrder (f : Stream) (n : ℕ) := ∑ i ∈ range n, penalty (f i)

def balance (k n : ℕ) :=
  gain k n + ((k:ℝ) - bill (greedy k) n) * stock (greedy k) n

theorem account_greedy (k n : ℕ) :
    twice k n (weight ∘ greedy k) (worth ∘ greedy k) =
      2 * (balance k n + paidOrder (greedy k) n) := by
  rw [twice,baseline,income_weight]
  have e : ∑ i ∈ range n, penalty (greedy k i) =
      (∑ i ∈ range n, entry (greedy k i)) +
      (∑ i ∈ range n, weight (greedy k i)*worth (greedy k i))/2 := by
    simp only [penalty,sum_add_distrib,Finset.sum_div]
  rw [balance,gain,paidOrder,e,sum_sub_distrib]
  simp only [Function.comp_apply,income,stock]
  ring

theorem penalty_lower {z : Item} (h : z.1.Prime) : -weight z ≤ penalty z := by
  have a := Real.log_nonneg (unit_min h)
  have f := Real.log_nonneg (by simp : (1:ℝ) ≤ (z.2:ℝ)+1)
  have w := weight_nonneg z
  have r : 0 ≤ worth z := (tauTerm_pos _).le
  rw [penalty,entry,stir]
  change -weight z ≤ weight z * _ + weight z * (Real.log (weight z) - 1) + weight z * worth z / 2
  nlinarith [mul_nonneg w a,mul_nonneg w f,mul_nonneg w r]

theorem square_charge (h : 0 < k) :
    price k * ((k:ℝ)-bill (greedy k) (span k))^2 ≤ radius k := by
  have x := price_pos h
  have d := sub_nonneg.mpr (Nat.cast_le.mpr (span_small h).le :
    (bill (greedy k) (span k):ℝ) ≤ k)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d (tail_bound h) 2) x.le).trans ?_
  rw [radius]
  apply le_of_eq
  field_simp

theorem dropped (u : Fast k) :
    J k - paidOrder (greedy k) (span k) ≤ balance k (trim k) + 3 * radius k := by
  let z := greedy k (trim k)
  have q : trim k ≤ span k := Nat.sub_le _ _
  have p := penalty_lower (greedy_prime u.1 q)
  have w := fee_bound u.1 q
  have l := worth_le z
  have b := tail_bound u.1
  have g : (bill (greedy k) (span k):ℝ) ≤ k := by exact_mod_cast (span_small u.1).le
  have e := greedy_exact u.1
  have s := twice_step (k:ℝ) (trim k) (weight ∘ greedy k) (worth ∘ greedy k)
  rw [u.successor,income_weight,account_greedy k (trim k)] at s
  rw [s] at e
  have t : paidOrder (greedy k) (span k) =
      paidOrder (greedy k) (trim k) + penalty (greedy k (trim k)) := by
    conv => lhs; rw [←u.successor]
    exact Finset.sum_range_succ _ _
  rw [t]
  have d := mul_le_mul_of_nonneg_left l
    (add_nonneg (weight_nonneg z) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr g)))
  simp only [Function.comp_apply] at e
  dsimp only [z] at d
  linarith only [e,p,d,b,w,square_charge u.1]

end
end Erdos1189.Refined
