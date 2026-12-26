import Erdos1189.HighSize
/-! Leave at least two slots for the terminal binary digit and the anchor. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
def trim (k : ℕ) := span k - 1
def size0 (k : ℕ) := bill (greedy k) (trim k)
def value0 (k : ℕ) := stock (greedy k) (trim k)
def Fast (k : ℕ) :=
  0 < k ∧ 1 ≤ Real.log k ∧ radius k * (5 + Real.log ((k:ℝ)+1)) ≤ k

theorem Fast.span_pos (u : Fast k) : 0 < span k := by
  by_contra! h
  have v := tail_bound u.1
  rw [Nat.eq_zero_of_le_zero h,show bill (greedy k) 0 = 0 by simp [bill],Nat.cast_zero] at v
  have l := Real.log_nonneg (by simp : (1:ℝ) ≤ (k:ℝ)+1)
  nlinarith [u.2.2,radius_pos u.1]

theorem Fast.successor (u : Fast k) : trim k+1 = span k :=
  Nat.sub_add_cancel u.span_pos

theorem Fast.remaining (u : Fast k) : size0 k + 2 ≤ k ∧ (k:ℝ) - size0 k ≤ 2 * radius k := by
  have q : trim k ≤ span k := Nat.sub_le _ _
  have f := (greedy_prime u.1 q).two_le
  have g : 1 ≤ fee (greedy k (trim k)) := by unfold fee; omega
  have e : bill (greedy k) (span k) = size0 k + fee (greedy k (trim k)) :=
    (congrArg (bill (greedy k)) u.successor.symm).trans (step_bill _ _)
  have s := span_small u.1
  have t := tail_bound u.1
  rw [e,Nat.cast_add] at t
  have z := fee_bound u.1 q
  unfold weight at z
  exact ⟨by omega,by linarith⟩

theorem value0_lower (u : Fast k) :
    Real.log 2 + Real.log ((k:ℝ)+1) ≤ value0 k := by
  have q : trim k ≤ span k := Nat.sub_le _ _
  have t : (size0 k:ℝ) ≤ radius k * value0 k := by
    rw [size0,bill,value0,stock,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun i m => ratio_from u.1 (le_trans (mem_range.mp m).le q)
  have f := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  apply le_of_mul_le_mul_left _ (radius_pos u.1)
  linarith only [t,mul_le_mul_of_nonneg_left f (radius_pos u.1).le,u.remaining.2,
    u.2.2,radius_pos u.1]

theorem stock_bound (k n : ℕ) : stock (greedy k) n ≤ n := by
  have h := sum_le_sum (s:=range n) (fun i _ => worth_le (greedy k i))
  simpa only [stock,sum_const,card_range,nsmul_eq_mul,mul_one] using h

theorem spend (u : Fast k) :
    proceeds k (trim k) +
      ((k:ℝ)-size0 k-2) * (value0 k - Real.log ((k:ℝ)+1)) ≤
      Real.log (irreducibleCount k : ℝ) := by
  have q : trim k ≤ span k := Nat.sub_le _ _
  obtain ⟨P,p,r,y,z⟩ := build_prefix u.1 u.2.1 q
  have g : ∀ i < trim k, greedy k i ∈ tags k :=
    fun i m => greedy_mem ((m.trans_le q).trans (span_lt u.1))
  exact many_to_count p (exp_le_k r g 2) y z u.remaining.1 (value0_lower u)

end
end Erdos1189.Refined
