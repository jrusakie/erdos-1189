import Erdos1189.DmSmooth
import Erdos1189.DlMarkers
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Inclusion-exclusion with a majorant for the floor error.
The small products have absolute error at most one. For long
products the bound by the expected count is sufficient. -/
namespace Erdos1189.Dense.Kl
open Finset Filter Real
open scoped Classical
noncomputable section

variable {S T M R : Scope} {n t p q H D s : ℕ}

def avoiding (S : Scope) (H : ℕ) := (Icc 1 H).filter fun a => ∀ p ∈ S, ¬p ∣ a

theorem bad_weight (S : Scope) (t : ℕ) :
    (if ∀ p ∈ S, ¬p ∣ t then (1:ℝ) else 0) =
      ∏ p ∈ S, (1 + (if p ∣ t then (-1:ℝ) else 0)) := by
  by_cases h : ∀ p ∈ S, ¬p ∣ t
  · rw [ite_eq_left h]
    exact (prod_eq_one fun p hp => by simp [h p hp]).symm
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨p,hp,d⟩ := h
  exact (prod_eq_zero hp (by simp [d])).symm

theorem marked_weight (pr : ∀ p ∈ S, Nat.Prime p) (ht : 0 < t) (h : T ⊆ S) :
    (∏ p ∈ T, (if p ∣ t then (-1:ℝ) else 0)) =
      if volume T ∣ t then (-1:ℝ)^T.card else 0 := by
  by_cases d : volume T ∣ t
  · rw [ite_eq_left d, ← prod_const]
    apply prod_congr rfl
    exact fun p hp => ite_eq_left ((dvd_prod_of_mem id hp).trans d)
  rw [ite_eq_right d]
  have z : ¬ ∀ p ∈ T, p ∣ t := by
    intro w
    have sub : T ⊆ t.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
      ⟨pr p (h hp),w p hp,ht.ne'⟩
    exact d ((Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _))
  push Not at z
  obtain ⟨p,hp,f⟩ := z
  exact prod_eq_zero hp (by simp [f])

theorem avoiding_formula (pr : ∀ p ∈ S, Nat.Prime p) (H : ℕ) :
    ((avoiding S H).card:ℝ) =
    ∑ T ∈ S.powerset, (-1:ℝ)^T.card * ((multiples H (volume T)).card:ℝ) := by
  calc
    _ = ∑ t ∈ Icc 1 H, (if ∀ p ∈ S, ¬p ∣ t then (1:ℝ) else 0) := by
      simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, avoiding]
    _ = ∑ t ∈ Icc 1 H, ∑ T ∈ S.powerset, ∏ p ∈ T, (if p ∣ t then (-1:ℝ) else 0) := by
      simp_rw [bad_weight,prod_one_add]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun T h => ?_
      calc
        _ = ∑ t ∈ Icc 1 H, if volume T ∣ t then (-1:ℝ)^T.card else 0 := by
          exact sum_congr rfl fun t ht => marked_weight pr (mem_Icc.mp ht).1 (mem_powerset.mp h)
        _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, multiples]

theorem weighted_rounding (pr : ∀ p ∈ S, Nat.Prime p)
    (u : ∀ p ∈ S, p ≤ n) (np : 0 < n) (sz : 2^D * n^D ≤ H)
    (h : T ⊆ S) :
    (2:ℝ)^D * |((multiples H (volume T)).card:ℝ) - H * (volume T:ℝ)⁻¹| ≤
      H * (∏ p ∈ T, (2:ℝ) * (p:ℝ)⁻¹) := by
  have v : 0 < volume T := prod_pos fun p hp => (pr _ (h hp)).pos
  rw [abs_of_nonpos (sub_nonpos.mpr (multiples_le H (volume T))), neg_sub,
    prod_mul_distrib, prod_const, prod_inv_distrib, ← Nat.cast_prod]
  change _ ≤ H * ((2:ℝ)^T.card * (volume T:ℝ)⁻¹)
  rcases le_total D T.card with l|l
  · have a : (2:ℝ)^D ≤ (2:ℝ)^T.card := pow_le_pow_right₀ (by norm_num) l
    rw [mul_left_comm (H:ℝ)]
    exact mul_le_mul a (sub_le_self _ (by positivity))
      (sub_nonneg.mpr (multiples_le _ _)) (by positivity)
  have lim : volume T ≤ n^D := by
    calc
      _ ≤ ∏ _p ∈ T, n := prod_le_prod fun i hi => u _ (h hi)
      _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right np l
  have bd : (2:ℝ)^D * (volume T:ℝ) ≤ H := by
    exact_mod_cast (Nat.mul_le_mul_left (2^D) lim).trans sz
  calc
    _ ≤ (2:ℝ)^D * 1 := mul_le_mul_of_nonneg_left (by linarith only [multiples_ge H v])
      (by positivity)
    _ ≤ H * (volume T:ℝ)⁻¹ := by
      rw [mul_one, ←div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact bd
    _ ≤ _ := by
      rw [mul_left_comm (H:ℝ) ((2:ℝ)^T.card)]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

theorem avoiding_error (pr : ∀ p ∈ S, Nat.Prime p)
    (u : ∀ p ∈ S, p ≤ n) (np : 0 < n) (sz : 2^D * n^D ≤ H) :
    (2:ℝ)^D * (((avoiding S H).card:ℝ) - H * ∏ p ∈ S, (1 + (-1:ℝ) * (p:ℝ)⁻¹)) ≤
      H * ∏ p ∈ S, (1 + (2:ℝ) * (p:ℝ)⁻¹) := by
  rw [avoiding_formula pr,prod_one_add,prod_one_add,mul_sum, ←sum_sub_distrib,
    mul_sum,mul_sum]
  refine sum_le_sum fun T h => ?_
  have eq : (∏ p ∈ T, (-1:ℝ) * (p:ℝ)⁻¹) = (-1:ℝ)^T.card * (volume T:ℝ)⁻¹ := by
    rw [prod_mul_distrib, prod_const, prod_inv_distrib, ←Nat.cast_prod, volume]
  rw [eq,mul_left_comm (H:ℝ), ←mul_sub]
  refine le_trans ?_ (weighted_rounding pr u np sz (mem_powerset.mp h))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (le_abs_self _).trans (by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul])

theorem exp_bound (S : Scope) (f : ℕ → ℝ) (nn : ∀ p ∈ S, 0 ≤ 1 + f p) :
    (∏ p ∈ S, (1 + f p)) ≤ exp (∑ p ∈ S, f p) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀ nn
  intro p _
  rw [add_comm]
  exact add_one_le_exp _

theorem avoiding_bound (pr : ∀ p ∈ S, Nat.Prime p)
    (u : ∀ p ∈ S, p ≤ n) (np : 0 < n) (sz : 2^D * n^D ≤ H) :
    ((avoiding S H).card:ℝ) ≤
      (exp (-∑ p ∈ S, (p:ℝ)⁻¹) + exp (2 * ∑ p ∈ S, (p:ℝ)⁻¹) / (2:ℝ)^D) * H := by
  have a := exp_bound S (fun p => (-1:ℝ) * (p:ℝ)⁻¹) (by
    intro p hp
    have e : (1:ℝ) ≤ p := by exact_mod_cast (pr p hp).one_le
    have h := inv_anti₀ zero_lt_one e
    rw [inv_one] at h
    linarith)
  have b := exp_bound S (fun p => (2:ℝ) * (p:ℝ)⁻¹) (by intros; positivity)
  rw [← mul_sum,neg_one_mul] at a
  rw [← mul_sum] at b
  rw [add_mul, mul_comm _ (H:ℝ), div_mul_eq_mul_div, mul_comm _ (H:ℝ), ← sub_le_iff_le_add',
    le_div_iff₀ (by positivity), mul_comm _ ((2:ℝ)^D)]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left a (by positivity)) _) (by positivity)).trans
    ((avoiding_error pr u np sz).trans (mul_le_mul_of_nonneg_left b (by positivity)))
end
end Erdos1189.Dense.Kl
