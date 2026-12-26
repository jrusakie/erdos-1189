import Erdos1189.DaFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

variable {S H B : Scope} {n J p : ℕ}

def cellWeight (H : Scope) (J p q : ℕ) : ℝ :=
  if q = p then 16*(J:ℝ) else if q ∈ H then 1 else 16*(J:ℝ) / q

theorem cell_pos (H : Scope) (J p q : ℕ) : 0 ≤ cellWeight H J p q := by
  unfold cellWeight
  split_ifs <;> positivity

theorem cell_total (hc : H.card ≤ J) (hJ : 0 < J)
    (hb : ∑ q ∈ B, (q:ℝ)⁻¹ ≤ 2) :
    ∑ q ∈ B, cellWeight H J p q ≤ 50 * (J:ℝ) := by
  have cmp (q : ℕ) (_ : q ∈ B) :
      cellWeight H J p q ≤ (if q = p then 16*(J:ℝ) else 0) +
          (if q ∈ H then 1 else 0) + 16*(J:ℝ)*(q:ℝ)⁻¹ := by
    unfold cellWeight
    simp only [div_eq_mul_inv]
    split_ifs <;>
      linarith [show (0:ℝ) ≤ 16*(J:ℝ)*(q:ℝ)⁻¹ by positivity]
  refine (sum_le_sum cmp).trans ?_
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_ite_eq',←sum_filter]
  have sub : (B.filter fun x => x ∈ H) ⊆ H := fun _ h => (mem_filter.mp h).2
  have e : ((B.filter fun x => x ∈ H).card:ℝ) ≤ J := by
    exact_mod_cast (card_le_card sub).trans hc
  rw [sum_const,nsmul_eq_mul,mul_one]
  split <;> linarith [mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 16*J by positivity)]

theorem cell_prod (hpp : p ∈ S) (out : p ∉ H) (p0 : 0 < p) :
    (∏ q ∈ S, cellWeight H J p q) =
      (p:ℝ) / (∏ q ∈ S \ H, ((q:ℝ)/(16*J))) := by
  have e : (∏ q ∈ S \ H, cellWeight H J p q) =
      (∏ q ∈ S, cellWeight H J p q) := by
    apply prod_subset sdiff_subset
    intro q hq h
    have e : q ∈ H := by by_contra ng; exact h (mem_sdiff.mpr ⟨hq,ng⟩)
    have ne : q ≠ p := by rintro rfl; contradiction
    simp [cellWeight,ne,e]
  rw [←e,div_eq_mul_inv,←prod_inv_distrib]
  calc
    _ = ∏ q ∈ S \ H, (if q = p then (p:ℝ) else 1) * ((q:ℝ)/(16*J))⁻¹ := by
      refine prod_congr rfl fun q hq => ?_
      have nh := (mem_sdiff.mp hq).2
      by_cases h : q = p
      · subst q
        simp only [cellWeight,↓reduceIte,inv_div]
        have e : (p:ℝ) ≠ 0 := by positivity
        field_simp
      simp [cellWeight,h,nh]
    _ = _ := by
      rw [prod_mul_distrib,prod_ite_eq',ite_eq_left (mem_sdiff.mpr ⟨hpp,out⟩)]
      
theorem cell_charge {a : ℕ} (h : n*a ≤ p) (hpp : p ∈ S) (out : p ∉ H)
    (p0 : 0 < p) (n0 : 0 < n) :
    (a:ℝ) / (∏ q ∈ S \ H, ((q:ℝ)/(16*J))) ≤
      (∏ q ∈ S, cellWeight H J p q) / n := by
  rw [cell_prod hpp out p0,div_right_comm]
  apply div_le_div_of_nonneg_right _ (Finset.prod_nonneg (fun _ _ => by positivity))
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)), mul_comm]
  exact_mod_cast h

end
end Erdos1189.Dense
