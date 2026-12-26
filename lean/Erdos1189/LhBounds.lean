import Erdos1189.LhLcm
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Three finite estimates for the two moments. The harmonic estimate
uses dyadic intervals, and the square tail is telescoped. -/
namespace Erdos1189.Sieved.Meter.Spare.Lh
open Finset
open scoped Classical
noncomputable section

theorem multiples (X a : ℕ) :
    (∑ d ∈ Icc 1 X, if a ∣ d then (1:ℝ) else 0) ≤ X*(a:ℝ)⁻¹ := by
  have t : ((Icc 1 X).filter (a ∣ ·)).card = X/a := by
    rw [←Nat.card_multiples']
    congr 1
    ext d
    rw [mem_filter,mem_Icc,mem_filter,mem_range]
    omega
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,t,←div_eq_mul_inv]
  exact Nat.cast_div_le

private theorem dyadic (n : ℕ) :
    (∑ a ∈ Icc 1 ((2:ℕ)^n), (a:ℝ)⁻¹) ≤ n+1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have p : 0 < (2:ℕ)^n := by positivity
    have u : Icc 1 ((2:ℕ)^(n+1)) = Icc 1 (2^n) ∪ Ioc (2^n) (2^(n+1)) := by
      ext i
      rw [mem_union,mem_Icc,mem_Icc,mem_Ioc,pow_succ]
      omega
    have t : Disjoint (Icc 1 ((2:ℕ)^n)) (Ioc (2^n) (2^(n+1))) :=
      disjoint_left.mpr fun _ h g => (mem_Ioc.mp g).1.not_ge (mem_Icc.mp h).2
    rw [u,sum_union t,Nat.cast_succ]
    refine add_le_add ih ?_
    have e : (∑ a ∈ Ioc ((2:ℕ)^n) (2^(n+1)), (a:ℝ)⁻¹) ≤
        ∑ _a ∈ Ioc ((2:ℕ)^n) (2^(n+1)), ((2^n:ℕ):ℝ)⁻¹ :=
      sum_le_sum fun _ h => inv_anti₀ (by positivity) (Nat.cast_le.mpr (mem_Ioc.mp h).1.le)
    rw [sum_const,Nat.card_Ioc,show (2:ℕ)^(n+1)-2^n=2^n by rw [pow_succ]; omega,
      nsmul_eq_mul,mul_inv_cancel₀ (by positivity)] at e
    exact e

theorem harmonic {Y n : ℕ} (s : Y ≤ 2^n) :
    (∑ a ∈ Icc 1 Y, (a:ℝ)⁻¹) ≤ n+1 := by
  refine le_trans ?_ (dyadic n)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right s) fun _ _ _ => by positivity

private theorem tail_diff {B X : ℕ} (p : 0 < B) (t : B ≤ X) :
    (∑ a ∈ Ioc B X, (a:ℝ)⁻¹*(a:ℝ)⁻¹) ≤ (B:ℝ)⁻¹-(X:ℝ)⁻¹ := by
  induction X,t using Nat.le_induction with
  | base => simp
  | succ X h ih =>
    have v : 0 < X := p.trans_le h
    have u : Ioc B (X+1) = insert (X+1) (Ioc B X) := by
      ext i
      rw [mem_insert,mem_Ioc,mem_Ioc]
      omega
    rw [u,sum_insert (by simp),Nat.cast_succ]
    have w := mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity : 0 < (X:ℝ)) (le_add_of_nonneg_right zero_le_one))
      (show 0 ≤ ((X:ℝ)+1)⁻¹ by positivity)
    have e : (X:ℝ)⁻¹*((X:ℝ)+1)⁻¹ = (X:ℝ)⁻¹-((X:ℝ)+1)⁻¹ := by
      field_simp
      ring
    linarith only [w,e,ih]

theorem square_tail {B : ℕ} (p : 0 < B) (X : ℕ) :
    (∑ a ∈ Ioc B X, (a:ℝ)⁻¹*(a:ℝ)⁻¹) ≤ (B:ℝ)⁻¹ := by
  rcases le_total B X with h|h
  · exact (tail_diff p h).trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty_of_le h,sum_empty]
    positivity

end
end Erdos1189.Sieved.Meter.Spare.Lh
