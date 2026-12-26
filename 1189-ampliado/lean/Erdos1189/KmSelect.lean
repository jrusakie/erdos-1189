import Erdos1189.KmSteps
import Erdos1189.DmMinimum

/-! Adjacent power heights at a fixed index overlap already at the
prescribed floor, despite the increasing exponent. -/
namespace Erdos1189.Dense.Km
open Finset Filter Real Topology
open scoped Classical
noncomputable section

abbrev m (k : ℕ) := (erdos_1189.parts.ii.answer k).1

variable {u k n : ℕ}

theorem eps_pos (u : ℕ) : 0 < eps u := by unfold eps; positivity

theorem eps_small (h : 100 ≤ u) : eps u ≤ 1/100 := by
  have t : 100 ≤ (2:ℝ)^u := by exact_mod_cast h.trans Nat.lt_two_pow_self.le
  exact one_div_le_one_div_of_le (by norm_num) t

theorem gap_exp (h : Large (D u) n) :
    ((600*D u:ℕ):ℝ)*(n:ℝ)⁻¹ ≤ eps u := by
  have t : 600*D u * 2^u ≤ n := calc
    _ ≤ D u * D u * D u :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_trans (by decide) h.ge)) (D_exp u)
    _ = D u ^ 3 := by ring
    _ ≤ D u ^ 5 := Nat.pow_le_pow_right h.pos (by decide)
    _ ≤ 2^(D u^5) := Nat.lt_two_pow_self.le
    _ ≤ _ := h.moderate
  have := h.npos
  rw [eps,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast t

theorem overlap (h : Large (D u) n) (hu : 100 ≤ u) :
    (1-log 2 - 2*eps u)*((n^(600*D u):ℕ):ℝ) ≤
      (1-log 2 - eps u)*(((n-1)^(600*D u):ℕ):ℝ) := by
  have p := h.npos
  have a : 0 < 1-log 2 - eps u := by linarith only [GridMass.log_two_small,eps_small hu]
  have z : 1-log 2 - eps u ≤ 1 := by linarith only [log_two_lower,eps_pos u]
  have b : 1-eps u ≤ (1-(n:ℝ)⁻¹)^(600*D u) :=
    (sub_le_sub_left (gap_exp h) 1).trans
      (bernoulli (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast p)) _)
  have f : (n:ℝ)-1 = (1-(n:ℝ)⁻¹)*n := by
    rw [sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_sub p,Nat.cast_one,f,mul_pow,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b a.le)
  linarith only [mul_le_of_le_one_left (eps_pos u).le z]

theorem choose_height (hd : 100000 ≤ D u) (hu : 100 ≤ u) (l : start u ≤ k) :
    ∃ n ≥ floorN u, (1-log 2 - 2*eps u)*((n^(600*D u):ℕ):ℝ) ≤ k ∧
      (k:ℝ) ≤ (1-log 2 - eps u)*((n^(600*D u):ℕ):ℝ) := by
  let q := 1-log 2 - eps u
  have t : 0 < 600*D u := by omega
  have p : 0 < q := by unfold q; linarith only [GridMass.log_two_small,eps_small hu]
  have w : q < 1 := by unfold q; linarith only [log_two_lower,eps_pos u]
  have f := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (power_top (600*D u) t)).const_mul_atTop p
  have e : ∃ n : ℕ, (k:ℝ) ≤ q*((n^(600*D u):ℕ):ℝ) :=
    (f.eventually (eventually_ge_atTop (k:ℝ))).exists
  have v := Nat.find_spec e
  have j : floorN u < Nat.find e := by
    by_contra! h
    have d : 0 < (start u:ℝ) := Nat.cast_pos.mpr (by unfold start floorN; positivity)
    have z := mul_lt_of_lt_one_left d w
    have y : (Nat.find e)^(600*D u) ≤ start u := Nat.pow_le_pow_left h _
    exact (v.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr y) p.le)).not_gt
      (z.trans_le (Nat.cast_le.mpr l))
  refine ⟨Nat.find e,j.le,?_,v⟩
  have y := lt_of_not_ge (Nat.find_min e (show Nat.find e-1 < Nat.find e by omega))
  exact (overlap (show Large (D u) (Nat.find e) from ⟨hd,j.le⟩) hu).trans y.le

theorem fit (w : Reaches) : ∀ᶠ u in atTop, ∀ k ≥ start u,
    (1-log 2 - 2*eps u)*(m k:ℝ) ≤ k := by
  filter_upwards [w,D_large,eventually_ge_atTop 100] with u hu hd t
  intro k hk
  obtain ⟨n,h,l,r⟩ := choose_height hd t hk
  obtain ⟨A,a,s,v⟩ := hu n h k l r
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (answer_le a s v))
    (by linarith only [GridMass.log_two_small,eps_small t])).trans l

end
end Erdos1189.Dense.Km
