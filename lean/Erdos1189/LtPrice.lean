import Erdos1189.LdData

/-! Markov's inequality at one half, followed by cancellation
of the factor u^10 in natural numbers. -/
namespace Erdos1189.Sieved.Meter.Spare
open Finset Grid Fixed
open scoped Classical
noncomputable section

variable {X Y u g d B H : ℕ}

def highFee (X H B : ℕ) :=
  (Icc 1 X).filter fun d => 1/2 < fee d H B

private theorem nonnegative (d H B : ℕ) : 0 ≤ fee d H B := by
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split <;> positivity

theorem highFee_count {n : ℕ} (p : 0 < B)
    (m : (∑ d ∈ Icc 1 X, fee d H B) ≤ (X:ℝ) * (n+1) / B) :
    (highFee X H B).card * B ≤ 2 * X * (n+1) := by
  have sub : highFee X H B ⊆ Icc 1 X := filter_subset _ _
  have bound : ((highFee X H B).card:ℝ) * (1/2) ≤ (X:ℝ) * (n+1) / B := by
    calc
      _ = ∑ _d ∈ highFee X H B, (1/2:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ d ∈ highFee X H B, fee d H B :=
        sum_le_sum fun d hd => (mem_filter.mp hd).2.le
      _ ≤ ∑ d ∈ Icc 1 X, fee d H B :=
        sum_le_sum_of_subset_of_nonneg sub fun d _ _ => nonnegative d H B
      _ ≤ _ := m
  rw [le_div_iff₀ (by positivity)] at bound
  have res : ((highFee X H B).card:ℝ) * B ≤ 2 * (X:ℝ) * (n+1) := by
    linarith only [bound]
  exact_mod_cast res

theorem highFee_bound (p : 1 ≤ u)
    (m : (∑ d ∈ Icc 1 X, fee d (2^(u^10)) (u^24)) ≤ (X:ℝ) * (↑(u^10:ℕ)+1) / ↑(u^24:ℕ)) :
    (highFee X (2^(u^10)) (u^24)).card * u^14 ≤ 4 * X := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos p 10)
  have ge : 1 ≤ u^10 := Nat.one_le_pow _ _ p
  rw [mul_assoc,←pow_add]
  exact (highFee_count (pow_pos p 24) m).trans
    ((Nat.mul_le_mul_left (2*X) (show u^10 + 1 ≤ 2*u^10 by omega)).trans_eq (by ring))

end
end Erdos1189.Sieved.Meter.Spare
