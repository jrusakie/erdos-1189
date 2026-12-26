import Erdos1189.FhRank
import Erdos1189.ShellEntropy

/-! The full middle-rank count is subexponential in the requested size.
The binomial coefficient uses the same tilted bound as the shell scan. -/
namespace Erdos1189.Fixed
open Finset Filter Topology Grid Erdos1189.Dense
open scoped Classical

private theorem pool_bound {k : ℕ} (a : 5 ≤ k) {r : ℝ} (p : 1 ≤ r) :
    ((Shell.stock k).choose k : ℝ) ≤
      Real.exp (Shell.rate (erdos_1189.parts.ii.answer k).1
        (smooth (erdos_1189.parts.ii.answer k).1).card k r * k) := by
  let m := (erdos_1189.parts.ii.answer k).1
  have pm : 0 < m := lt_of_lt_of_le (Nat.succ_pos k) (size_lower (answer_least a).1)
  have pm' : 0 < (m:ℝ) := by positivity
  have sub : (Shell.Hull.stockAt m).powersetCard k ⊆ Shell.endpoints k (smooth m) := by
    intro A h
    obtain ⟨s,e⟩ := mem_powersetCard.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr (s.trans (Shell.pooling (le_refl m))), e.ge⟩
  have cnt := card_le_card sub
  rw [card_powersetCard] at cnt
  have t := (Nat.cast_le (α:=ℝ)).mpr (cnt.trans (Nat.le_mul_of_pos_left _ pm))
  rw [Nat.cast_mul] at t
  have pos : 0 < r := by linarith
  have c := mul_le_mul_of_nonneg_left (Shell.tilt p (smooth m) k) pm'.le
  rw [Shell.identity _ _ _ _ (by omega),Real.exp_sub,Real.exp_add,
    Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity : 0 < 1+r),
    Real.exp_log pos,Real.exp_log pm',le_div_iff₀ (by positivity)]
  rw [←mul_assoc] at c
  exact (mul_le_mul_of_nonneg_right t (by positivity)).trans c

theorem pool_subexponential {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ((Shell.stock k).choose k : ℝ) < Real.exp (ε*k) := by
  obtain ⟨r,l,b⟩ := Shell.small_rate p
  filter_upwards [eventually_ge_atTop 5,(Shell.rate_limit r).eventually (gt_mem_nhds b)]
    with k h q
  exact (pool_bound h l).trans_lt (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right q (by exact_mod_cast (show 0 < k by omega))))

private theorem overhead_small {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ((((Shell.stock k+2)^8 * 2^(64*threshold k)) : ℕ):ℝ) <
      Real.exp (ε*k) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.log ((2:ℝ)^512) / ε)
  have h := (div_lt_iff₀ p).mp hL
  filter_upwards [middle_overhead 0 1,threshold_small L] with k oh t
  simp only [pow_zero, one_mul,Nat.sub_zero] at oh
  have o := oh.le.trans (Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^512)
    (Nat.div_le_self (threshold k) 4))
  have u : ((((Shell.stock k+2)^8 * 2^(64*threshold k)) : ℕ):ℝ) ≤
      ((2:ℝ)^512)^threshold k := by exact_mod_cast o
  refine u.trans_lt ?_
  have e : ((2:ℝ)^512)^threshold k =
      Real.exp ((threshold k:ℝ)*Real.log ((2:ℝ)^512)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  rw [e,Real.exp_lt_exp]
  have tk : (L:ℝ)*threshold k < (k : ℝ) := by exact_mod_cast t
  calc
    _ ≤ (threshold k:ℝ)*((L:ℝ)*ε) := mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _)
    _ = ε*((L:ℝ)*threshold k) := by ring
    _ < ε*k := mul_lt_mul_of_pos_left tk p

theorem mid_subexponential {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (midCost k : ℝ) < Real.exp (ε * k) := by
  filter_upwards [pool_subexponential (half_pos p),overhead_small (half_pos p)] with k b g
  rw [midCost, mul_assoc, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right b.le (Nat.cast_nonneg _)).trans_lt ?_
  refine (mul_lt_mul_of_pos_left g (Real.exp_pos _)).trans_eq ?_
  rw [←Real.exp_add, ←add_mul, add_halves]

end Erdos1189.Fixed
