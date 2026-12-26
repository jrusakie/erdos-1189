import Erdos1189.ShellNodes

namespace Erdos1189.Shell
open Finset Filter Topology Grid Transport Direct Split Erdos1189.Dense
open scoped Classical
noncomputable section

variable {k x n m T u : ℕ} {R D A : Mask}

theorem tilt {r : ℝ} (p : 1 ≤ r) (D : Mask) (k : ℕ) :
    ((endpoints k D).card:ℝ) * r^k ≤ (1+r)^D.card := by
  have pos : 0 < r := by linarith
  calc
    _ = ∑ _A ∈ endpoints k D, r^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ A ∈ endpoints k D, r^A.card := sum_le_sum fun _ m =>
      pow_le_pow_right₀ p (mem_filter.mp m).2
    _ ≤ ∑ A ∈ D.powerset, r^A.card := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (1+r)^D.card := by
      rw [←prod_const,prod_one_add]
      simp only [prod_const]

def rate (m n k : ℕ) (r : ℝ) :=
  Real.log m / k + ((n:ℝ)-k)/k * Real.log (1+r) + (Real.log (1+r)-Real.log r)

theorem identity (m n k : ℕ) (r : ℝ) (pk : 0 < k) :
    rate m n k r * k = Real.log m + n * Real.log (1+r) - k * Real.log r := by
  have pk' : (k:ℝ) ≠ 0 := by positivity
  unfold rate
  field_simp
  ring

theorem finite (a : 5 ≤ k) {r : ℝ} (p : 1 ≤ r) :
    (expense queries k:ℝ) ≤
      Real.exp (rate (erdos_1189.parts.ii.answer k).1
        (smooth (erdos_1189.parts.ii.answer k).1).card k r * k) := by
  have pos : 0 < r := by linarith
  let m := (erdos_1189.parts.ii.answer k).1
  have pm : 0 < m := lt_of_lt_of_le (Nat.succ_pos k) (size_lower (answer_least a).1)
  have pm' : 0 < (m:ℝ) := by positivity
  have c := mul_le_mul_of_nonneg_left (tilt p (smooth m) k) pm'.le
  have t := (Nat.cast_le (α:=ℝ)).mpr (total_le a)
  rw [Nat.cast_mul] at t
  rw [identity _ _ _ _ (by omega),Real.exp_sub,Real.exp_add,
    Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity : 0 < 1+r),
    Real.exp_log pos,Real.exp_log pm']
  rw [le_div_iff₀ (by positivity)]
  rw [←mul_assoc] at c
  exact (mul_le_mul_of_nonneg_right t (by positivity)).trans c

theorem height_term :
    Tendsto (fun k : ℕ => Real.log (erdos_1189.parts.ii.answer k).1 / k) atTop (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have c := (t.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp answer_top)).mul
    asymptotic_minimum
  rw [zero_mul] at c
  refine c.congr' ?_
  filter_upwards [eventually_gt_atTop 0,answer_top.eventually (eventually_gt_atTop 0)]
    with k h y
  change (Real.log (erdos_1189.parts.ii.answer k).1 /
    (erdos_1189.parts.ii.answer k).1) * ((erdos_1189.parts.ii.answer k).1 / (k:ℝ)) = _
  field_simp

theorem rate_limit (r : ℝ) :
    Tendsto (fun k : ℕ => rate (erdos_1189.parts.ii.answer k).1
      (smooth (erdos_1189.parts.ii.answer k).1).card k r)
        atTop (𝓝 (Real.log (1+r)-Real.log r)) := by
  have v := (height_term.add ((minimum_gap saturation).mul_const (Real.log (1+r)))).add_const
    (Real.log (1+r)-Real.log r)
  rw [zero_mul,zero_add,zero_add] at v
  exact v

theorem small_rate {ε : ℝ} (p : 0 < ε) : ∃ r : ℝ, 1 ≤ r ∧ Real.log (1+r)-Real.log r < ε := by
  obtain ⟨r,h⟩ := exists_gt (max (1:ℝ) (1/ε))
  obtain ⟨l,u⟩ := max_lt_iff.mp h
  have y : 0 < r := by linarith
  refine ⟨r,l.le,?_⟩
  rw [←Real.log_div (by positivity) y.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans_lt ?_
  rw [sub_lt_iff_lt_add,div_lt_iff₀ y]
  linarith [(div_lt_iff₀ p).mp u]

theorem subexponential {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (expense queries k:ℝ) < Real.exp (ε*k) := by
  obtain ⟨r,l,b⟩ := small_rate p
  filter_upwards [eventually_ge_atTop 5,(rate_limit r).eventually (gt_mem_nhds b)]
    with k h q
  exact (finite h l).trans_lt (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right q (by exact_mod_cast (show 0 < k by omega))))

end
end Erdos1189.Shell
