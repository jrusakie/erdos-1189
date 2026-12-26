import Erdos1189.DmMertens

/-! Discrete partial summation. The error over any interval starting
at m is at most 41/log m + 1/m, uniformly in the upper endpoint. -/
namespace Erdos1189.Dense
open Finset Filter Real
open scoped Classical
noncomputable section

variable {m n : ℕ}

def inverses (n : ℕ) := ∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹
def adjustment (n : ℕ) := (mertensWeight n - log n) * (log n)⁻¹
def remainder (n : ℕ) := inverses n - log (log n) - adjustment n
def budget (n : ℕ) := 21 * (log n)⁻¹ + (n:ℝ)⁻¹

theorem log_increment {a b : ℝ} (p : 0 < a) (l : a ≤ b) (t : b-a ≤ 1) :
    |(b-a)*b⁻¹ - (log b - log a)| ≤ a⁻¹ - b⁻¹ := by
  have v := p.trans_le l
  have g := log_le_sub_one_of_pos (div_pos v p)
  have f := log_le_sub_one_of_pos (div_pos p v)
  rw [log_div v.ne' p.ne',div_eq_mul_inv] at g
  rw [log_div p.ne' v.ne',div_eq_mul_inv] at f
  have q := mul_le_mul_of_nonneg_right t (sub_nonneg.mpr (one_div_le_one_div_of_le p l))
  rw [one_div,one_div] at q
  exact abs_le.mpr ⟨by linarith only [g,q,mul_inv_cancel₀ p.ne'],
    by linarith only [f,mul_inv_cancel₀ v.ne',inv_anti₀ p l]⟩

theorem inverse_increment (v : 1 < n) :
    |inverses (n+1) - inverses n - (mertensWeight (n+1) - mertensWeight n) * (log (↑(n+1):ℝ))⁻¹| ≤
      (n:ℝ)⁻¹ - (↑(n+1):ℝ)⁻¹ := by
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (show 0 < n by omega)
  have q : 0 ≤ (n:ℝ)⁻¹ - (↑(n+1):ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ p (by exact_mod_cast Nat.le_succ n))
  rw [inverses,mertensWeight,Nat.primesLE_succ]
  split
  next h =>
    simp only [sum_insert (Nat.notMem_primesLE _),inverses,mertensWeight,add_sub_cancel_right]
    have w := (log_pos (by exact_mod_cast h.one_lt : (1:ℝ)<↑(n+1))).ne'
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ w,one_mul,
      Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    rw [Nat.cast_add,Nat.cast_one] at q
    exact (abs_of_nonpos (by linarith)).trans_le (by linarith)
  next =>
    simpa [inverses,mertensWeight] using q

theorem remainder_step (v : 1 < n) :
    |remainder (n+1) - remainder n| ≤ budget n - budget (n+1) := by
  have g : (1:ℝ) < n := by exact_mod_cast v
  have p := log_pos g
  have m : log n ≤ log (↑(n+1):ℝ) := log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
  have t : log (↑(n+1):ℝ) - log n ≤ 1 := by
    have q := (Refined.log_steps (n:=n) (by linarith)).1
    rw [Nat.cast_succ] at *
    linarith only [q, mul_le_mul_of_nonneg_right g.le (sub_nonneg.mpr m)]
  have w := log_increment p m t
  have b := mul_le_mul_of_nonneg_right (first_estimate (show 0<n by omega))
    (sub_nonneg.mpr (inv_anti₀ p m))
  rw [←abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ p m))] at b
  rw [←abs_mul,abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ p m))] at b
  have r := inverse_increment v
  rw [abs_le] at w b r ⊢
  unfold remainder adjustment budget
  constructor <;> linarith only [w.1,w.2,b.1,b.2,r.1,r.2]

theorem remainder_between (u : 1 < m) (t : m ≤ n) :
    |remainder n - remainder m| ≤ budget m - budget n := by
  induction n, t using Nat.le_induction with
  | base => simp
  | succ n t ih =>
    exact (abs_sub_le _ (remainder n) _).trans ((add_le_add (remainder_step (u.trans_le t))
      ih).trans_eq (by ring))

theorem adjustment_le (u : 1 < m) : |adjustment m| ≤ 20 * (log m)⁻¹ := by
  have p : 0 < log m := log_pos (by exact_mod_cast u)
  rw [adjustment,abs_mul,abs_of_pos (inv_pos.mpr p)]
  exact mul_le_mul_of_nonneg_right (first_estimate (by omega)) (by positivity)

theorem inverse_error (u : 1 < m) (t : m ≤ n) :
    |inverses n - inverses m - (log (log n) - log (log m))| ≤
      41 * (log m)⁻¹ + (m:ℝ)⁻¹ := by
  have f := remainder_between u t
  have g := adjustment_le u
  have h := adjustment_le (u.trans_le t)
  have p : 0 < log n := log_pos (by exact_mod_cast u.trans_le t)
  have b : 0 ≤ (n:ℝ)⁻¹ := by positivity
  rw [abs_le] at f g h ⊢
  unfold remainder budget at f
  constructor <;> linarith only [f.1,f.2,g.1,g.2,h.1,h.2,inv_pos.mpr p,b]

end
end Erdos1189.Dense
