import Erdos1189.LtPowers

/-! If the least common multiple is expensive, many small
divisors are present. Only one instance of the moment bound is used. -/
namespace Erdos1189.Sieved.Meter.Spare
open Finset Grid Fixed
open scoped Classical
noncomputable section

variable {X Y u g d B H : ℕ}

def largeBase (X u : ℕ) :=
  (Icc 1 X).filter fun d => 2^(u^10) < base d ((u^24)^2)

theorem largeBase_count (X u : ℕ) :
    (largeBase X u).card * u^18 ≤
      48^2 * ∑ d ∈ Icc 1 X, (low d ((u^24)^2)).card^2 := by
  let f (d : ℕ) := (low d ((u^24)^2)).card^2
  have sub : largeBase X u ⊆ Icc 1 X := filter_subset _ _
  calc
    _ = ∑ _d ∈ largeBase X u, u^18 := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ d ∈ largeBase X u, 48^2 * f d := by
      apply sum_le_sum
      intro d hd
      have h := Nat.pow_le_pow_left (many_low (mem_filter.mp hd).2) 2
      rw [mul_pow,←pow_mul] at h
      exact h
    _ = 48^2 * ∑ d ∈ largeBase X u, f d := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub)

theorem largeBase_bound (p : 1 ≤ u)
    (m : (∑ d ∈ Icc 1 X, (low d ((u^24)^2)).card^2) ≤ X * (u*48+1)^3) :
    (largeBase X u).card * u^14 ≤ (48^2 * 49^3) * X := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos p 3)
  calc
    _ = (largeBase X u).card * u^(14+3) := by rw [pow_add,mul_assoc]
    _ ≤ (largeBase X u).card * u^18 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by decide))
    _ ≤ 48^2 * (X * (u*48+1)^3) := (largeBase_count X u).trans (Nat.mul_le_mul_left _ m)
    _ ≤ 48^2 * (X * (49*u)^3) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by ring

end
end Erdos1189.Sieved.Meter.Spare
