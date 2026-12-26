import Erdos1189.AlmostTied
/-! Return to actual factorials. When the crossing item fits exactly,
include its entire cost in the price as well. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
open Real 
variable {B C h r : ℕ} {K : ℝ} {f : ℕ → ℕ}

def exactPenalty (x : Item) :=
  weight x * log ((x.2:ℝ)+1) + logFac (fee x) + weight x * worth x/2

def completeSteps (k : ℕ) :=
  if bill (greedy k) (crossing k) = k then crossing k else span k

def fullPrice (k : ℕ) := ∑ i ∈ range (completeSteps k), exactPenalty (greedy k i)

theorem exact_positive (x : Item) : 0 ≤ exactPenalty x := by
  have v := weight_nonneg x
  have t := logFac_pos (fee x)
  have f : 0 < worth x := tauTerm_pos _
  have g : 0 ≤ log ((x.2:ℝ)+1) := log_nonneg (by simp)
  unfold exactPenalty
  positivity

theorem crossing_part (h : 0 < k) :
    ∑ i ∈ range (span k), exactPenalty (greedy k i) ≤ fullPrice k ∧
    fullPrice k ≤ (∑ i ∈ range (span k), exactPenalty (greedy k i))
      + exactPenalty (greedy k (span k)) := by
  unfold fullPrice completeSteps
  split
  · rw [←succ_span h,Finset.sum_range_succ]
    exact ⟨le_add_of_nonneg_right (exact_positive _),le_rfl⟩
  · exact ⟨le_rfl,le_add_of_nonneg_right (exact_positive _)⟩

theorem price_at_least (h : 0 < k) : paidOrder (greedy k) (span k) ≤ fullPrice k := by
  refine le_trans (sum_le_sum fun i _ => ?_) (crossing_part h).1
  unfold penalty entry exactPenalty
  exact add_le_add (add_le_add le_rfl (factorial_cost _).1) le_rfl

variable (z : Window K k)
include z

theorem Window.delta (x : Item) (p : x.1.Prime) (v : weight x ≤ radius k) :
    exactPenalty x ≤ penalty x + (1+log k) := by
  have w := log_le_log (weight_pos p) (v.trans (z.next.le.trans z.dk))
  change log (fee x:ℝ) ≤ log k at w
  unfold exactPenalty penalty entry
  linarith only [w,(factorial_cost (fee x)).2]

theorem Window.last_price :
    exactPenalty (greedy k (span k)) ≤ 3 * radius k * log k := by
  let x := greedy k (span k)
  have u := fee_bound z.pos (le_refl (span k))
  change weight x ≤ radius k at u
  have s := u.trans (z.next.le.trans z.dk)
  have p := greedy_prime z.pos (le_refl (span k))
  have g : x ∈ tags k := greedy_mem (span_lt z.pos)
  have h : (x.2:ℝ)+1 ≤ k := by exact_mod_cast (mem_tags.mp g).2.2
  have q := (logFac_simple (n:=fee x) (Nat.sub_pos_of_lt p.one_lt)).trans
    (mul_le_mul_of_nonneg_left (log_le_log (weight_pos (i:=x) p) s) (weight_nonneg x))
  have b := mul_le_mul_of_nonneg_left (log_le_log (by positivity) h) (weight_nonneg x)
  have y := mul_le_mul_of_nonneg_left ((worth_le x).trans z.l1) (weight_nonneg x)
  change exactPenalty x ≤ _
  rw [exactPenalty]
  change logFac (fee x) ≤ weight x*log k at q
  linarith only [q,b,y,mul_le_mul_of_nonneg_right u z.lp.le,mul_nonneg (weight_nonneg x) z.lp.le]

theorem Window.return_price :
    fullPrice k ≤ paidOrder (greedy k) (span k) + 7 * remCost k := by
  have t := sum_le_sum (s:=Finset.range (span k)) fun i m =>
    z.delta _ (greedy_prime z.pos (mem_range.mp m).le) (fee_bound z.pos (mem_range.mp m).le)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at t
  have v : (span k:ℝ) ≤ 2 * radius k * log k :=
    (span_bound z.pos).trans (by
      linarith only [mul_le_mul_of_nonneg_left (log_later' z.pos z.l1) (radius_pos z.pos).le])
  have g := mul_le_mul v (show 1+log k ≤ 2*log k by linarith [z.l1])
    (by have := z.lp; positivity) (by have := radius_pos z.pos; have := z.lp; positivity)
  have q := z.radius_rem (n:=1) (by decide)
  rw [pow_one] at q
  unfold paidOrder
  linarith only [t,g,q,z.radius_rem (n:=2) (by decide),z.last_price,(crossing_part z.pos).2]


def constantE (K : ℝ) := surcharge K + 3*(2+2*K^2) + 32

theorem Window.uniform :
    |log (irreducibleCount k:ℝ) - J k + fullPrice k| ≤ constantE K * allowanceE k := by
  have t := mul_le_mul_of_nonneg_left z.rem_le (show 0 ≤ 2+2*K^2 by positivity)
  have f := mul_nonneg (sq_nonneg K) z.E_pos.le
  rw [abs_le]
  unfold constantE
  constructor
  · have l := refined_lower z.fast
    unfold surcharge
    linarith only [l,price_at_least z.pos,z.rem_le,z.radius_rem (n:=2) (by decide),f,z.E_pos]
  · linarith only [z.log_upper,z.close,z.return_price,t,z.rem_le,z.E_pos]

end
end Erdos1189.Refined
