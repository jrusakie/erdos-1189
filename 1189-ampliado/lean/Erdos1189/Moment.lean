import Erdos1189.Dominates
/-! Logarithmic moment and comparison on a single annulus. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
def liftLog (a : ℝ) (p : ℕ) := width p * Real.log (a / width p)
def M (a : ℝ) := ∑ p ∈ band a, liftLog a p
def normM (a : ℝ) (k : ℕ) := M (a*X k) / k

theorem lift_nonneg (v : 0 ≤ a) (m : p ∈ band a) : 0 ≤ liftLog a p := by
  obtain ⟨h,t⟩ := (mem_band v).mp m
  have x := width_pos h
  exact mul_nonneg x.le (Real.log_nonneg ((one_le_div x).mpr t))

theorem M_nonneg (v : 0 ≤ a) : 0 ≤ M a := sum_nonneg fun _ m => lift_nonneg v m

theorem M_le (v : 0 ≤ a) : M a ≤ a * (band a).card := by
  calc
    _ ≤ ∑ _ ∈ band a, a := by
      refine sum_le_sum fun p m => ?_
      obtain ⟨h,t⟩ := (mem_band v).mp m
      have b := width_pos h
      have z := Real.log_le_sub_one_of_pos (div_pos (b.trans_le t) b)
      refine le_trans (mul_le_mul_of_nonneg_left z b.le) ?_
      rw [mul_sub,mul_div_cancel₀ _ b.ne',mul_one]
      linarith
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem M_local (v : 0 < a) (m : p ∈ band a) (l : 0 < b) :
    liftLog a p - liftLog b p = width p * Real.log (a/b) := by
  have g := width_pos ((mem_band v.le).mp m).1
  unfold liftLog
  rw [Real.log_div v.ne' g.ne',Real.log_div l.ne' g.ne',Real.log_div v.ne' l.ne']
  ring

theorem M_diff (v : 0 < b) (t : b ≤ a) :
    H b * Real.log (a/b) ≤ M a - M b ∧ M a - M b ≤ H a * Real.log (a/b) := by
  have u := v.trans_le t
  have e := band_mono t
  have f : ∀ p ∈ band b, liftLog a p - liftLog b p = width p * Real.log (a/b) :=
    fun p m => M_local u (e m) v
  constructor
  · have g : ∑ p ∈ band b, liftLog a p ≤ M a :=
      sum_le_sum_of_subset_of_nonneg e fun _ m _ => lift_nonneg u.le m
    apply le_trans _ (sub_le_sub g (le_refl (M b)))
    rw [H,sum_mul,M,←sum_sub_distrib]
    exact (sum_congr rfl fun p m => (f p m).symm).le
  rw [sub_le_comm,H,sum_mul,M,←sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ band b, (liftLog a p - width p * Real.log (a/b)) := by
      refine sum_le_sum_of_subset_of_nonpos e ?_
      intro p m n
      obtain ⟨h,y⟩ := (mem_band u.le).mp m
      have q : b ≤ width p := le_of_not_ge fun z => n ((mem_band v.le).mpr ⟨h,z⟩)
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log
        (div_pos u (width_pos h)) (div_le_div_of_nonneg_left u.le v q)) (width_pos h).le)
    _ = _ := sum_congr rfl fun p m => by linarith only [f p m]

end
end Erdos1189.Refined
