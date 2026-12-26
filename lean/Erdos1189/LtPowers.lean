import Erdos1189.LdData
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Log

/-! A small factor left in the quotient forces divisibility by a
power above the cutoff. The factor need not be prime. -/
namespace Erdos1189.Sieved.Meter.Spare
open Finset Grid Fixed
open scoped Classical
noncomputable section

variable {X Y u g d B H : ℕ}

theorem base_dvd (d Y : ℕ) : base d Y ∣ d :=
  Finset.lcm_dvd fun _ h => (mem_filter.mp h).2

theorem divisor_base (h : g ∣ d) (p : 0 < g) (le : g ≤ Y) : g ∣ base d Y :=
  Finset.dvd_lcm (f:=id) (mem_filter.mpr ⟨mem_Icc.mpr ⟨p,le⟩,h⟩)

theorem power_next (h : g ∣ d / base d Y) {a : ℕ} (dv : g^a ∣ base d Y) :
    g^(a+1) ∣ d := by
  rw [pow_succ]
  exact (mul_dvd_mul dv h).trans (dvd_of_eq (Nat.mul_div_cancel' (base_dvd d Y)))

theorem power_crosses (p : 1 < g) (y : 0 < Y) (h : g ∣ d / base d Y) :
    g^(Nat.log g Y + 1) ∣ d := by
  have pos : 0 < g := Nat.zero_lt_one.trans p
  have lift (a : ℕ) (ha : g^a ≤ Y) : g^a ∣ base d Y := by
    induction a with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ a ih =>
      have le := (Nat.pow_le_pow_right pos (Nat.le_succ a)).trans ha
      exact divisor_base (power_next h (ih le)) (pow_pos pos _) ha
  exact power_next h (lift _ (Nat.pow_log_le_self _ y.ne'))

theorem base_le_pow (d Y : ℕ) : base d Y ≤ Y^(low d Y).card := by
  have p : 0 < ∏ x ∈ low d Y, id x :=
    prod_pos fun x hx => (mem_Icc.mp (mem_filter.mp hx).1).1
  exact (Nat.le_of_dvd p (lcm_dvd_prod (low d Y) id)).trans
    (prod_le_pow_card _ _ Y fun x hx => (mem_Icc.mp (mem_filter.mp hx).1).2)

theorem cutoff_pow (u : ℕ) : (u^24)^2 ≤ 2^(u*48) := by
  rw [←pow_mul,pow_mul 2 u]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem many_low (h : 2^(u^10) < base d ((u^24)^2)) :
    u^9 ≤ 48 * (low d ((u^24)^2)).card := by
  by_contra! hle
  apply h.not_ge
  refine (base_le_pow ..).trans ((Nat.pow_le_pow_left (cutoff_pow u) _).trans ?_)
  rw [←pow_mul,mul_assoc]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left u hle.le).trans_eq (pow_succ' u 9).symm

end
end Erdos1189.Sieved.Meter.Spare
