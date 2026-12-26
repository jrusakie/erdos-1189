import Erdos1189.GlobalBand
/-! A summable majorant independent of the prime depth, without a moving split. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
def wall (d : ℝ) (t : ℕ) :=
  (d*tauTerm t) * (band (d*tauTerm t)).card
def tailUnit (t : ℕ) := Real.sqrt ((t:ℝ)+1) / ((t:ℝ)+1)^2

theorem wall_nonneg (v : 0 ≤ d) (t : ℕ) : 0 ≤ wall d t :=
  mul_nonneg (mul_nonneg v (tauTerm_pos _).le) (Nat.cast_nonneg _)

theorem log_multiple (v : 0 < d) (t : ℕ) :
    Real.log d ≤ Real.log (d*tauTerm t) + Real.log ((t:ℝ)+2) := by
  have b := tauTerm_pos t
  rw [←Real.log_mul (by positivity) (by positivity),mul_assoc]
  exact Real.log_le_log v (le_mul_of_one_le_right v.le
    ((div_le_iff₀ (by positivity)).mp (tau_lower t)))

theorem wall_bound : ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d →
    ∀ t, wall d t * Real.log d ≤ d^2 * C * tailUnit t := by
  obtain ⟨B,h,g⟩ := global_band
  refine ⟨B+4,by linarith,?_⟩
  intro d v t
  let a := d * tauTerm t
  have x : 0 < a := mul_pos v (tauTerm_pos _)
  have f : a ≤ d * (1 / ((t:ℝ)+1)) :=
    mul_le_mul_of_nonneg_left (tauTerm_le_inv _) v.le
  let y := Real.sqrt ((t:ℝ)+1)
  have yp : 1 ≤ y := Real.one_le_sqrt.mpr (by simp)
  have u : ((band a).card:ℝ) * Real.log d ≤ (B+4) * y * a := by
    refine (mul_le_mul_of_nonneg_left (log_multiple v t) (Nat.cast_nonneg _)).trans ?_
    rw [mul_add]
    have b : ((band a).card:ℝ) * Real.log ((t:ℝ)+2) ≤ a * (4 * y) :=
      mul_le_mul (count_band x.le) (log_plus _) (Real.log_nonneg (by linarith)) x.le
    have e := le_mul_of_one_le_right (show 0 ≤ B*a from mul_nonneg (by linarith) x.le) yp
    exact (add_le_add (g _ x) b).trans (by linarith)
  change a * ((band a).card:ℝ) * Real.log d ≤ _
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left u x.le).trans ?_
  calc
    _ = a^2 * ((B+4)*y) := by ring
    _ ≤ (d * (1 / ((t:ℝ)+1)))^2 * ((B+4)*y) :=
       mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x.le f _) (mul_nonneg (by linarith) (by linarith))
    _ = _ := by unfold tailUnit; dsimp [y]; field_simp

end
end Erdos1189.Refined
