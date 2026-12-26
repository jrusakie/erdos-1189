import Erdos1189.LmBudget
import Erdos1189.LtRare

namespace Erdos1189.Sieved.Meter.Spare
open Finset
open scoped Classical
noncomputable section

private theorem squares (X : ℕ) :
    (∑ u ∈ Icc 1 X, (u:ℝ)⁻¹*(u:ℝ)⁻¹) ≤ 2 := by
  by_cases z : 1 ≤ X
  · have e : Icc 1 X = insert 1 (Ioc 1 X) := by
      ext i
      rw [mem_insert,mem_Icc,mem_Ioc]
      omega
    rw [e,sum_insert (by simp)]
    have t := Lh.square_tail (by decide : 0 < 1) X
    norm_num at t ⊢
    linarith
  rw [Icc_eq_empty_of_lt (by omega),sum_empty]
  norm_num

private theorem summed {M X : ℕ} (f : ℕ → ℕ)
    (h : ∀ u ∈ Icc 1 X, f u * u^2 ≤ M) :
    (∑ u ∈ Icc 1 X, f u) ≤ M * 2 := by
  have t : ∀ u ∈ Icc 1 X, (f u:ℝ) ≤ (M:ℝ) * ((u:ℝ)⁻¹*(u:ℝ)⁻¹) := by
    intro u m
    have hu : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u from (mem_Icc.mp m).1)
    rw [← mul_inv,← div_eq_mul_inv,le_div_iff₀ (by positivity),← sq]
    exact_mod_cast h u m
  have a := sum_le_sum t
  rw [← Finset.mul_sum] at a
  exact_mod_cast (a.trans (mul_le_mul_of_nonneg_left (squares X) (Nat.cast_nonneg M)))

theorem linear_bill : ∃ K : ℕ, ∀ X : ℕ,
    (∑ d ∈ Icc 1 X, bill X d) ≤ K * X := by
  obtain ⟨C,c⟩ := rare
  refine ⟨2+2^10*C*2,fun X => ?_⟩
  have t : ∀ u ∈ Icc 1 X, (∑ d ∈ Icc 1 X, debt d u) * u^2 ≤ 2^10*(C*X) := by
    intro u m
    have p := (mem_Icc.mp m).1
    let N := ((Icc 1 X).filter (fun d => ¬Ready d (2^(u^10)) (u^24))).card
    simp only [debt,← sum_filter,sum_const,smul_eq_mul]
    change N * (u+1)^10 * u^2 ≤ _
    calc
      _ ≤ N * (2*u)^10 * u^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = 2^10 * (N * u^12) := by ring
      _ ≤ 2^10 * (N * u^14) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by decide)))
      _ ≤ _ := Nat.mul_le_mul_left _ (c X u p)
  have g := summed (fun u => ∑ d ∈ Icc 1 X, debt d u) t
  simp only [bill,sum_add_distrib,sum_const,Nat.card_Icc,smul_eq_mul,Nat.add_sub_cancel]
  rw [Finset.sum_comm]
  exact (Nat.add_le_add_left g _).trans_eq (by ring)

end
end Erdos1189.Sieved.Meter.Spare
