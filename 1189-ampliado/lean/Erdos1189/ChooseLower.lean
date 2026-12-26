import Erdos1189.Factorial
/-! Control of sampling without replacement once the fresh pool has size k². -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Erdos1189BBMST
variable {p t s k n j i : ℕ} {a b d : ℝ}

theorem log_choose {c H : ℕ} (u : c ≤ H) :
    (c:ℝ) * Real.log (↑(H+1-c : ℕ)) - logFac c ≤ Real.log (↑(H.choose c)) := by
  have p := Nat.choose_pos u
  have l := c.factorial_pos
  have s : 0 < H + 1 - c := by omega
  have h : ((↑(H+1-c : ℕ) : ℝ)^c) ≤ (c.factorial : ℝ) * H.choose c := by
    exact_mod_cast (H.pow_sub_le_descFactorial c).trans_eq
      (Nat.descFactorial_eq_factorial_mul_choose H c)
  have f := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)] at f
  unfold logFac
  linarith

theorem large_choose {H c : ℕ} (p : 0 < k) (v : c ≤ k) (t : k^2 ≤ H) :
    (c:ℝ) * Real.log H - logFac c - (c:ℝ) * (2/k) ≤ Real.log (↑(H.choose c)) := by
  have u : c ≤ H := v.trans ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) k).trans t)
  have x : (0:ℝ)<k := Nat.cast_pos.mpr p
  have g : (k:ℝ)^2 ≤ H := by exact_mod_cast t
  have h : (0:ℝ) < H := (pow_pos x 2).trans_le g
  have q : (c:ℝ) ≤ k := by exact_mod_cast v
  have y : (0:ℝ) < (↑(H+1-c : ℕ)) := Nat.cast_pos.mpr (by omega)
  have b : Real.log H - Real.log (↑(H+1-c : ℕ)) ≤ 2/(k:ℝ) := by
    rw [←Real.log_div h.ne' y.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos h y)).trans ?_
    rw [div_sub_one y.ne',div_le_div_iff₀ y x,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_right q x.le,sq_nonneg ((k:ℝ)-1)]
  have l := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg c)
  exact le_trans (by linarith only [l]) (log_choose u)

end
end Erdos1189.Refined
