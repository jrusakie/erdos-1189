import Erdos1189.Formula

/-!
# Exact enumeration by coefficient extraction and two tests at zero
-/

noncomputable section
open Finset
namespace Erdos1189

variable {M : Finset ℕ} {N k x : ℕ}

theorem height_bound (hs : M ⊆ Icc 2 x) (hc : M.card = k) :
    (∏ m ∈ M, (m : ℤ)) ≤ (↑(x ^ k) : ℤ) := by
  rw [← Nat.cast_prod]
  apply Nat.cast_le.mpr
  rw [← hc, ← prod_const]
  exact prod_le_prod fun _ hm => (mem_Icc.mp (hs hm)).2

theorem point_indicator (hn : 0 < N) (hd : ∀ m ∈ Icc 2 x, m ∣ N)
    (hs : M ⊆ Icc 2 x) (hc : M.card = k) :
    (indicator N k x).value M =
      if test N M then ((height k x).factorial : ℤ) else 0 := by
  have h : ∀ m ∈ M, 1 < m := fun m hm => (mem_Icc.mp (hs hm)).1
  have hp := height_bound hs hc
  have h₀ : 0 ≤ (allColumns N).value M := by rw [all_value]; exact sieve_nonneg N h
  have h₁ : 0 ≤ (oneLess N (Icc 2 x) k).value M := by
    rw [oneLess_value N hs hc]
    exact deletion_nonneg N h
  have hu : (allColumns N).value M ≤ height k x := by
    rw [all_value]
    exact ((sieve_le N h).trans hp).trans
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)))
  have hv : (oneLess N (Icc 2 x) k).value M ≤ height k x := by
    rw [oneLess_value N hs hc, height, Nat.cast_mul]
    refine (deletion_le N h).trans ?_
    rw [hc]
    exact mul_le_mul (by exact_mod_cast Nat.le_succ k) hp
      ((sieve_nonneg N h).trans (sieve_le N h)) (Nat.cast_nonneg _)
  rw [indicator, Columns.value_sub, Columns.zero_test _ _ _ h₁ hv,
    Columns.zero_test _ _ _ h₀ hu, oneLess_value N hs hc, all_value]
  rw [all_value] at h₀
  by_cases hz : sieve N M = 0
  · have hd' := zero_implies_zero hn h (fun _ hm => hd _ (hs hm)) hz
    simp [test, hz, hd']
  · have hpos : 0 < sieve N M := lt_of_le_of_ne h₀ (Ne.symm hz)
    simp [test, hpos, hz]

theorem coefficient_count (k x N : ℕ) (hn : 0 < N) (hd : ∀ m ∈ Icc 2 x, m ∣ N) :
    (indicator N k x).extract (Icc 2 x) k =
      (countTo k x : ℤ) * (height k x).factorial := by
  rw [Columns.extract_eq, countTo, catalogue_common k x N hn hd]
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun _ hm => point_indicator hn hd
    (mem_powersetCard.mp hm).1 (mem_powersetCard.mp hm).2

theorem formula_eq (k x : ℕ) : formula k x = countTo k x := by
  have hd : ∀ m ∈ Icc 2 x, m ∣ x.factorial :=
    fun m hm => Nat.dvd_factorial (Nat.zero_lt_one.trans (mem_Icc.mp hm).1) (mem_Icc.mp hm).2
  have hne : ((height k x).factorial : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (height k x)).ne'
  rw [formula, coefficient_count k x _ (Nat.factorial_pos x) hd,
    Int.mul_ediv_cancel _ hne, Int.toNat_natCast]

def formulaExtrema (k : ℕ) : ℕ × ℕ :=
  (((range (bound k)).filter (fun x => formula k x = 0)).card,
   ((range (bound k)).filter (fun x => formula k x < formula k (bound k))).card)

theorem formulaExtrema_eq (k : ℕ) : formulaExtrema k = extrema k := by
  have hf : formula k = countTo k := funext (formula_eq k)
  unfold formulaExtrema
  rw [hf]
  rfl

end Erdos1189
