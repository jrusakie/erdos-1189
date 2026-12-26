import Erdos1189.DenseGrid
import Erdos1189.Factorial
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial

/-! A bounded-error form of Mertens' first estimate with denominator p - 1.
Legendre's digit formula and Chebyshev's bound suffice. -/
namespace Erdos1189.Dense
open Finset Filter Real
open scoped Classical
noncomputable section

variable {p n m : ℕ}

def mertensWeight (n : ℕ) := ∑ p ∈ Nat.primesLE n, log p / (p-1 : ℝ)

theorem log_factorial_eq (n : ℕ) :
    Refined.logFac n = ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * log p := by
  have v : n.factorial.primeFactors = Nat.primesLE n := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1,h.1⟩,
      fun h => ⟨h.2,h.2.dvd_factorial.mpr h.1,n.factorial_ne_zero⟩⟩
  have f := Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero
  rw [v] at f
  unfold Refined.logFac
  conv_lhs => rw [f,Nat.cast_prod]
  rw [log_prod]
  · simp only [Nat.cast_pow,log_pow]
  · intro p h
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primesLE h).ne_zero)

theorem digit_bound {b : ℕ} (l : List ℕ) (h : ∀ a ∈ l, a < b) :
    l.sum ≤ (b-1) * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have u := h a (by simp)
    have v := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    rw [List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem legendre_bounds (h : p.Prime) (v : 0 < n) :
    (n.factorial.factorization p:ℝ) ≤ (n:ℝ)/(p-1:ℝ) ∧
    (n:ℝ)/(p-1:ℝ) ≤ (n.factorial.factorization p:ℝ) + ((p.log n:ℝ)+1) := by
  have t := digit_bound (p.digits n) (fun _ m => Nat.digits_lt_base h.one_lt m)
  rw [Nat.length_digits p n h.one_lt v.ne'] at t
  have u := Nat.sub_one_mul_factorization_factorial (n:=n) h
  have b : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast h.one_lt)
  have l : n.factorial.factorization p * (p-1) ≤ n := by
    rw [mul_comm,u]; exact Nat.sub_le _ _
  have g : n ≤ (n.factorial.factorization p + (p.log n + 1)) * (p-1) := by
    rw [mul_comm,mul_add,u]; omega
  rw [le_div_iff₀ b,div_le_iff₀ b,← Nat.cast_one (R:=ℝ),← Nat.cast_sub h.one_lt.le]
  exact ⟨by exact_mod_cast l,by exact_mod_cast g⟩

theorem first_estimate (v : 0 < n) : |mertensWeight n - log n| ≤ 20 := by
  have t : Refined.logFac n ≤ n * mertensWeight n := by
    rw [log_factorial_eq,mertensWeight,mul_sum]
    refine sum_le_sum fun p m => ?_
    have h := Nat.prime_of_mem_primesLE m
    rw [←mul_div_assoc,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (legendre_bounds h v).1
      (log_nonneg (by exact_mod_cast h.one_le))
  have s : n * mertensWeight n ≤ Refined.logFac n + (Chebyshev.psi n + Chebyshev.theta n) := by
    rw [log_factorial_eq,mertensWeight,mul_sum,Chebyshev.psi_eq_sum_mul_log_prime,
      Chebyshev.theta_eq_sum_primesLE_log,←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun p m => ?_
    have h := Nat.prime_of_mem_primesLE m
    have q := mul_le_mul_of_nonneg_right (legendre_bounds h v).2
      (log_nonneg (by exact_mod_cast h.one_le) : 0 ≤ log p)
    rw [←mul_div_assoc,mul_div_right_comm]
    linarith only [q]
  have z : 0 < (n:ℝ) := Nat.cast_pos.mpr v
  have l := (Refined.factorial_cost n).1
  unfold Refined.stir at l
  have g := Chebyshev.psi_le_const_mul_self z.le
  have e := Chebyshev.theta_le_psi n
  have b := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)) z.le
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ z <;>
    linarith only [t,s,g,e,l,b,z,Refined.logFac_simple v]

end
end Erdos1189.Dense
