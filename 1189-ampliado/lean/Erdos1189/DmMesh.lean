import Erdos1189.DmMass

namespace Erdos1189.Dense.GridMass
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b d i j k m n p q x B D K : ℕ} {u v w : BandSet}

/-! Bounds for the excluded cells and the residual term. -/

theorem warning_card (B D : ℕ) : (warnings B D).card ≤ 300 := by
  let U := Ico (200*D-100) (200*D+100)
  let V := Ico (300*D-100) (300*D)
  have f : warnings B D ⊆ U ∪ V := by
    intro i e
    obtain ⟨_,u,g⟩ := mem_filter.mp e
    rw [mem_union,mem_Ico,mem_Ico]
    unfold Allowed at g
    omega
  refine (card_le_card f).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ico,Nat.card_Ico]
  omega

theorem warning_sum (h : 0 < B) (D : ℕ) :
    (∑ i ∈ warnings B D, mass i) ≤ 300 * (B:ℝ)⁻¹ := by
  refine (sum_le_card_nsmul _ _ _ (fun i m =>
    mass_cap h (mem_Ico.mp (mem_filter.mp m).1).1)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast warning_card B D) (by positivity)

theorem grid_card (h : 0 < a) (B : ℕ) :
    ((grid B (a*B)).card:ℝ) + B = 600*a*B := by
  have g : B ≤ 600*(a*B) := by
    rw [←mul_assoc]
    exact Nat.le_mul_of_pos_left B (by positivity)
  rw [grid,Nat.card_Ico,Nat.cast_sub g]
  push_cast
  ring

theorem near_sum (h : 0 < B) (t : 0 < a) (K : ℕ) :
    (∑ i ∈ grid B (a*B), ∑ j ∈ nextTo K i, mass i * mass j) ≤
      600 * a * gap K * (B:ℝ)⁻¹ := by
  have z : ((grid B (a*B)).card:ℝ) ≤ 600*a*B := by
    linarith only [grid_card t B,Nat.cast_nonneg (α:=ℝ) B]
  have v (i : ℕ) (u : i ∈ grid B (a*B)) :
      (∑ j ∈ nextTo K i, mass i * mass j) ≤ gap K * ((B:ℝ)⁻¹ * (B:ℝ)⁻¹) := by
    have e := (mem_Ico.mp u).1
    have g : (nextTo K i).card ≤ gap K := by rw [nextTo,Nat.card_Ico]; omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g) (by positivity))
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun j m => ?_
    have s := e.trans (show i < j from (mem_Ico.mp m).1).le
    exact mul_le_mul (mass_cap h e) (mass_cap h s) (mass_nn (h.trans_le s)) (by positivity)
  refine (sum_le_card_nsmul _ _ _ v).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right z (by positivity)).trans_eq (by field_simp)

theorem residual_mass (h : 0 < B) (t : 0 < a) (b : 200 + 1200*a ≤ B) :
    (edge (a*B):ℝ) - (∑ i ∈ grid B (a*B), (i:ℝ) * floorMass i) ≤ 3 * B := by
  have g := sum_le_sum (s:=grid B (a*B)) fun i u => floor_cost h (mem_Ico.mp u).1
  rw [sum_const,nsmul_eq_mul] at g
  have z : ((grid B (a*B)).card:ℝ) ≤ 600*a*B := by
    linarith only [grid_card t B,Nat.cast_nonneg (α:=ℝ) B]
  have v := mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ (B:ℝ)⁻¹)
  rw [mul_inv_cancel_right₀ (by positivity : (B:ℝ) ≠ 0)] at v
  have s : 200 + 1200*(a:ℝ) ≤ B := by exact_mod_cast b
  rw [edge]
  push_cast
  linarith only [g,v,s,grid_card t B,Nat.cast_nonneg (α:=ℝ) B]

end
end Erdos1189.Dense.GridMass
