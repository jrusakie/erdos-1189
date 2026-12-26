import Erdos1189.DmPassing

namespace Erdos1189.Dense.GridMass
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b d i j k m n p q x B D K : ℕ} {u v w : BandSet}

/-! Bounds at one level and exact first moment on the grid. -/

theorem mass_bounds (v : 0 < i) :
    ((i:ℝ)+1)⁻¹ ≤ mass i ∧ mass i ≤ (i:ℝ)⁻¹ := by
  have p : 0 < (i:ℝ) := by exact_mod_cast v
  have g := Refined.log_steps p
  rw [mass,log_div (by positivity) p.ne',←one_div,←one_div (i:ℝ),div_le_iff₀ (by positivity),
    le_div_iff₀ p]
  exact ⟨by linarith only [g.2],by linarith only [g.1]⟩

theorem mass_nn (v : 0 < i) : 0 ≤ mass i :=
  le_trans (by positivity) (mass_bounds v).1

theorem mass_cap (v : 0 < B) (e : B ≤ i) : mass i ≤ (B:ℝ)⁻¹ :=
  (mass_bounds (v.trans_le e)).2.trans (inv_anti₀ (by positivity) (by exact_mod_cast e))

theorem floor_cost (v : 0 < B) (e : B ≤ i) :
    1 - 2 * (B:ℝ)⁻¹ ≤ i * floorMass i := by
  have h := v.trans_le e
  have p : (0:ℝ) < i := by exact_mod_cast h
  have f := mul_le_mul_of_nonneg_left (mass_bounds h).2 p.le
  rw [mul_inv_cancel₀ p.ne'] at f
  have g := mul_le_mul_of_nonneg_left (mass_bounds h).1 p.le
  have y := mul_le_mul_of_nonneg_right f (mass_nn h)
  have w : (B:ℝ) ≤ i := by exact_mod_cast e
  have b := inv_anti₀ (show (0:ℝ)<B by positivity) (show (B:ℝ) ≤ i+1 by linarith)
  unfold floorMass
  linarith only [g,y,b,mass_cap v e,mul_inv_cancel₀ (by positivity : (i:ℝ)+1 ≠ 0)]

theorem mass_sum (v : 0 < B) (e : B ≤ m) :
    ∑ i ∈ Ico B m, mass i = log m - log B := by
  induction m, e using Nat.le_induction with
  | base => simp
  | succ m t ih =>
    have u : 0 < (m:ℝ) := by exact_mod_cast v.trans_le t
    rw [sum_Ico_succ_top t,ih,mass,log_div (by positivity) u.ne',Nat.cast_succ]
    ring

theorem grid_sum (v : 0 < B) (t : 0 < a) :
    ∑ i ∈ grid B (a*B), mass i = log (600:ℝ) + log a := by
  have g : B ≤ 600*(a*B) := by
    rw [←mul_assoc]
    exact Nat.le_mul_of_pos_left B (by positivity)
  rw [grid,mass_sum v g,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity)]
  ring

theorem deck_weight_le (t : 0 < B) (u : v ∈ deck B D) : weight v ≤ (B:ℝ)⁻¹ := by
  have r := mem_deck.mp u
  have h (i : ℕ) (e : i ∈ v) : 0 < i := (at_grid t (r.1 e)).1
  obtain ⟨i,m⟩ := r.2.1.1.1
  have v0 : (1:ℝ) ≤ B := by exact_mod_cast t
  have s : weight v ≤ ∏ _i ∈ v, (B:ℝ)⁻¹ :=
    Finset.prod_le_prod₀ (fun i e => mass_nn (h i e)) (fun _ e => mass_cap t (mem_Ico.mp (r.1 e)).1)
  rw [prod_const] at s
  exact s.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ v0)
    (card_pos.mpr ⟨i,m⟩).ne')

theorem deck_weight_nn (t : 0 < B) (u : v ∈ deck B D) : 0 ≤ weight v :=
  prod_nonneg fun _ m => mass_nn (at_grid t ((mem_deck.mp u).1 m)).1

end
end Erdos1189.Dense.GridMass
