import Erdos1189.Coefficient
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Weighted extraction and the largest reciprocal sum

The integer printed in a sufficiently large base contains the entire
distribution of reciprocal sums. Its highest occupied position yields
the maximum by taking an integer logarithm.
-/

noncomputable section
open Finset
namespace Erdos1189

def mark (w : ℕ → ℕ) : Columns where
  I := Unit
  index := inferInstance
  coeff _ := 1
  weight _ d := w d

theorem mark_value (w : ℕ → ℕ) (M : Finset ℕ) :
    (mark w).value M = ↑(∏ m ∈ M, w m) := by
  change (∑ _ : Unit, (1 : ℤ) * ∏ m ∈ M, (w m : ℤ)) = _
  simp

def weighted (k x : ℕ) (w : ℕ → ℕ) : ℕ :=
  ((((mark w).times (indicator x.factorial k x)).extract (Icc 2 x) k) /
    (height k x).factorial).toNat

theorem weighted_eq (k x : ℕ) (w : ℕ → ℕ) :
    weighted k x w = ∑ M ∈ catalogue k x, ∏ m ∈ M, w m := by
  have hd : ∀ m ∈ Icc 2 x, m ∣ x.factorial := fun m hm =>
    Nat.dvd_factorial (Nat.zero_lt_one.trans (mem_Icc.mp hm).1) (mem_Icc.mp hm).2
  have he : ((mark w).times (indicator x.factorial k x)).extract (Icc 2 x) k =
      (↑(∑ M ∈ catalogue k x, ∏ m ∈ M, w m) : ℤ) * (height k x).factorial := by
    rw [Columns.extract_eq, catalogue_factorial, Nat.cast_sum, sum_mul, sum_filter]
    refine sum_congr rfl fun M hm => ?_
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hm
    rw [Columns.value_times, mark_value, point_indicator (Nat.factorial_pos x) hd hs hc]
    split <;> simp
  have hne : ((height k x).factorial : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  rw [weighted, he, Int.mul_ediv_cancel _ hne, Int.toNat_natCast]

def radix (x : ℕ) := 2 ^ (Icc 2 x).card + 1

def score (x : ℕ) (M : Finset ℕ) := ∑ m ∈ M, x.factorial / m

def distribution (k x : ℕ) := weighted k x (fun m => radix x ^ (x.factorial / m))

def peak (k x : ℕ) := Nat.log (radix x) (distribution k x)

theorem distribution_eq (k x : ℕ) :
    distribution k x = ∑ M ∈ catalogue k x, radix x ^ score x M := by
  simp only [distribution, weighted_eq, score, prod_pow_eq_pow_sum]

theorem card_lt_radix (k x : ℕ) : (catalogue k x).card < radix x := by
  have hs : catalogue k x ⊆ (Icc 2 x).powerset := by
    intro M hm
    exact mem_powerset.mpr (mem_powersetCard.mp (mem_filter.mp hm).1).1
  rw [radix, ← card_powerset]
  exact Nat.lt_succ_of_le (card_le_card hs)

theorem peak_eq {k x : ℕ} {M : Finset ℕ} (hm : M ∈ catalogue k x)
    (hmax : ∀ A ∈ catalogue k x, score x A ≤ score x M) : peak k x = score x M := by
  rw [peak, distribution_eq]
  have hr : 0 < radix x := (Nat.zero_le _).trans_lt (card_lt_radix k x)
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact single_le_sum (f := fun A => radix x ^ score x A) (fun _ _ => Nat.zero_le _) hm
  · calc
      _ ≤ ∑ _A ∈ catalogue k x, radix x ^ score x M :=
        sum_le_sum fun A ha => Nat.pow_le_pow_right hr (hmax A ha)
      _ = (catalogue k x).card * radix x ^ score x M := by rw [sum_const, smul_eq_mul]
      _ < radix x * radix x ^ score x M :=
        Nat.mul_lt_mul_of_pos_right (card_lt_radix k x) (pow_pos hr _)
      _ = _ := (pow_succ' _ _).symm

theorem score_eq {k x : ℕ} {M : Finset ℕ} (hm : M ∈ catalogue k x) :
    (score x M : ℝ) / x.factorial = ∑ m ∈ M, (m : ℝ)⁻¹ := by
  have hf : (x.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos x).ne'
  rw [score, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun m h => ?_
  have hd : m ∣ x.factorial :=
    Nat.dvd_factorial (Nat.zero_lt_one.trans ((mem_catalogue.mp hm).1.1.1 m h))
      ((mem_catalogue.mp hm).2.2 m h)
  rw [Nat.cast_div_charZero hd, div_eq_iff hf, div_eq_mul_inv, mul_comm]

def maxReciprocalSum (k : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k ∧
    s = ∑ m ∈ M, (m : ℝ)⁻¹}

def formulaReciprocal (k : ℕ) : ℝ :=
  (peak k (bound k) : ℝ) / (bound k).factorial

theorem exact_reciprocal (k : ℕ) : maxReciprocalSum k = formulaReciprocal k := by
  unfold maxReciprocalSum formulaReciprocal
  by_cases hn : (catalogue k (bound k)).Nonempty
  · obtain ⟨M, hm, hmax⟩ := exists_max_image _ (score (bound k)) hn
    rw [peak_eq hm hmax]
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · exact ⟨M, (mem_full.mp hm).1, (mem_full.mp hm).2, score_eq hm⟩
    · rintro _ ⟨A, hi, hc, rfl⟩
      have ha := mem_full.mpr ⟨hi, hc⟩
      rw [← score_eq ha]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hmax A ha) (Nat.cast_nonneg _)
  · have hs : {s : ℝ | ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k ∧
        s = ∑ m ∈ M, (m : ℝ)⁻¹} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro s ⟨M, hi, hc, -⟩
      exact hn ⟨M, mem_full.mpr ⟨hi, hc⟩⟩
    rw [hs, Real.sSup_empty, peak, distribution_eq, not_nonempty_iff_eq_empty.mp hn,
      sum_empty, Nat.log_zero_right, Nat.cast_zero, zero_div]

end Erdos1189
