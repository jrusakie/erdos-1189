import Erdos1189.KaHeight
import Erdos1189.JeAnswer
import Erdos1189.ShellNodes

/-! A logarithmic weight can be paid by shifting the comparison
through a fixed number of consecutive stable layers. The excess here
is the excess of the exact one-label pool at the optimum. -/
namespace Erdos1189.Sieved.Logarithmic
open Finset Filter Real Grid Fixed Erdos1189.Dense
open scoped Classical
noncomputable section

def rho (k : ℕ) : ℝ := 2 * ((((finalStock k).card-k : ℕ):ℝ)) / k

theorem rho_nonneg (k : ℕ) : 0 ≤ rho k := by unfold rho; positivity

theorem rho_le (k : ℕ) :
    rho k ≤ 2*((((smooth (Km.m k)).card-k : ℕ):ℝ)) / k := by
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
  exact Nat.cast_le.mpr (Nat.sub_le_sub_right (card_le_card (Shell.pooling le_rfl)) k)

theorem weight (w : Km.Reaches) : ∃ a : ℕ, 0 < a ∧ ∀ᶠ k : ℕ in atTop, log k * rho k ^ a ≤ 1 := by
  obtain ⟨a,p,t⟩ := Km.transfer w
  refine ⟨a,p,?_⟩
  filter_upwards [t,eventually_ge_atTop 1] with k e h
  have pos := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast h)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rho_nonneg k) (rho_le k) a) pos).trans e.2

variable {k j : ℕ}

theorem shift (r : Room (finalStock k) k) (p : 0 < k) (t : k ≤ j) :
    ((level (finalStock k) (j+1)).card:ℝ) ≤ rho k * (level (finalStock k) j).card := by
  rw [rho,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (k:ℝ)),mul_comm]
  exact_mod_cast down r t

theorem shifts (r : Room (finalStock k) k) (p : 0 < k) (t : k ≤ j) (d : ℕ) :
    ((level (finalStock k) (j+d)).card:ℝ) ≤ rho k ^ d * (level (finalStock k) j).card := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',mul_assoc]
    exact (shift r p (show k ≤ j+d by omega)).trans (mul_le_mul_of_nonneg_left ih (rho_nonneg k))

theorem paid (w : Km.Reaches) (B : ℕ) : ∃ d : ℕ, ∀ᶠ k : ℕ in atTop, ∀ j ≥ k,
    log k ^ B * ((level (finalStock k) (j+d)).card:ℝ) ≤ (level (finalStock k) j).card := by
  obtain ⟨a,_,t⟩ := weight w
  refine ⟨a*B,?_⟩
  filter_upwards [t,room_final,eventually_ge_atTop 1] with k e r h
  have pos := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast h)
  intro j hj
  refine (mul_le_mul_of_nonneg_left (shifts r h hj _) (pow_nonneg pos B)).trans ?_
  rw [←mul_assoc,pow_mul,←mul_pow]
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (mul_nonneg pos (pow_nonneg (rho_nonneg k) a)) e)

end
end Erdos1189.Sieved.Logarithmic
