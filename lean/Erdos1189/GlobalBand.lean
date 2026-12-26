import Erdos1189.BandCost
/-! A single constant in the moving tail, from the prime counting limit. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
theorem count_band (v : 0 ≤ a) : ((band a).card:ℝ) ≤ a := by
  have t : band a ⊆ Icc 2 ⌊a+1⌋₊ := by
    intro p m
    exact mem_Icc.mpr ⟨((mem_band v).mp m).1.two_le,mem_Iic.mp (mem_filter.mp m).1⟩
  have b := card_le_card t
  rw [Nat.card_Icc] at b
  have y : 1 ≤ ⌊a+1⌋₊ := Nat.le_floor (by norm_num; linarith)
  have f : (band a).card + 1 ≤ ⌊a+1⌋₊ := by omega
  have r : ((band a).card:ℝ) + 1 ≤ (⌊a+1⌋₊:ℝ) := by exact_mod_cast f
  linarith [Nat.floor_le (by positivity : 0 ≤ a+1)]

theorem global_band : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 0 < x →
    ((band x).card:ℝ) * Real.log x ≤ C*x := by
  obtain ⟨b,t⟩ := eventually_atTop.1
    ((Count1189.pnt_ratio Count1189.primeLimit).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)))
  refine ⟨max 4 b,le_trans (by norm_num) (le_max_left _ _),fun x h => ?_⟩
  rcases le_total x b with l|l
  · have u : Real.log x ≤ max 4 b :=
      (Real.log_le_sub_one_of_pos h).trans (le_trans (by linarith) (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (count_band h.le) (le_trans (by norm_num) (le_max_left _ _)))
  by_cases m : x ≤ 1
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (Real.log_nonpos h.le m)).trans (by positivity)
  have v := t (x+1) (by linarith)
  change ((band x).card : ℝ) * Real.log (x+1) / (x+1) < 2 at v
  have z := (div_lt_iff₀ (by positivity : 0 < x+1)).mp v
  refine (mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith : x ≤ x+1))
    (Nat.cast_nonneg _)).trans (le_trans (b:=4*x) ?_ (mul_le_mul_of_nonneg_right
      (le_max_left _ _) h.le))
  linarith

theorem log_plus (t : ℕ) :
    Real.log ((t:ℝ)+2) ≤ 4 * Real.sqrt ((t:ℝ)+1) := by
  have a : 1 ≤ Real.sqrt ((t:ℝ)+1) := Real.one_le_sqrt.mpr (by simp)
  have g : (t:ℝ)+2 ≤ 2*((t:ℝ)+1) := by linarith
  have b := Real.log_le_log (by positivity) g
  rw [Real.log_mul (by norm_num) (by positivity)] at b
  have u := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt ((t:ℝ)+1))
  rw [Real.log_sqrt (by positivity)] at u
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end
end Erdos1189.Refined
