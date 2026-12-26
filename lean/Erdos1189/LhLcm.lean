import Erdos1189.LdData
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-! Charge a pair to its gcd and its two reduced entries. This injection
needs no estimate for the density of coprime pairs. -/
namespace Erdos1189.Sieved.Meter.Spare
open Finset
open scoped Classical
noncomputable section

namespace Lh

private def pack (r : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let g := Nat.gcd r.1 r.2
  (g,r.1/g,r.2/g)

private def unpack (t : ℕ × ℕ × ℕ) : ℕ × ℕ := (t.1*t.2.1,t.1*t.2.2)

private theorem unpack_pack (r : ℕ × ℕ) : unpack (pack r) = r := by
  rcases r with ⟨a,b⟩
  simp only [unpack,pack,Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]

private theorem pack_mem {a b Y : ℕ} (u : a ∈ Icc 1 Y) (v : b ∈ Icc 1 Y) :
    pack (a,b) ∈ (Icc 1 Y ×ˢ (Icc 1 Y ×ˢ Icc 1 Y)) := by
  obtain ⟨p,h⟩ := mem_Icc.mp u
  obtain ⟨q,t⟩ := mem_Icc.mp v
  have y := Nat.gcd_pos_of_pos_left b p
  have i := Nat.le_of_dvd p (Nat.gcd_dvd_left a b)
  have j := Nat.le_of_dvd q (Nat.gcd_dvd_right a b)
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨y,i.trans h⟩,mem_product.mpr
    ⟨mem_Icc.mpr ⟨Nat.div_pos i y,(Nat.div_le_self _ _).trans h⟩,
      mem_Icc.mpr ⟨Nat.div_pos j y,(Nat.div_le_self _ _).trans t⟩⟩⟩

private def price (t : ℕ × ℕ × ℕ) : ℝ :=
  (t.1:ℝ)⁻¹ * ((t.2.1:ℝ)⁻¹ * (t.2.2:ℝ)⁻¹)

private theorem price_pack {a : ℕ} (p : 0 < a) (b : ℕ) :
    ((Nat.lcm a b:ℕ):ℝ)⁻¹ = price (pack (a,b)) := by
  let g := Nat.gcd a b
  have e : Nat.lcm a b = g * (a/g * (b/g)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left b p)
    calc
      _ = a*b := Nat.gcd_mul_lcm _ _
      _ = (g*(a/g))*(g*(b/g)) := by
        rw [Nat.mul_div_cancel' (show g ∣ a from Nat.gcd_dvd_left a b),
          Nat.mul_div_cancel' (show g ∣ b from Nat.gcd_dvd_right a b)]
      _ = g*(g*(a/g * (b/g))) := by ac_rfl
  rw [e,Nat.cast_mul,Nat.cast_mul,mul_inv,mul_inv]
  rfl

theorem lcm_sum (Y : ℕ) :
    (∑ a ∈ Icc 1 Y, ∑ b ∈ Icc 1 Y, ((Nat.lcm a b:ℕ):ℝ)⁻¹) ≤
      (∑ a ∈ Icc 1 Y, (a:ℝ)⁻¹)^3 := by
  let S := Icc 1 Y
  have t : (S ×ˢ S).image pack ⊆ S ×ˢ (S ×ˢ S) := by
    intro w h
    obtain ⟨⟨a,b⟩,u,rfl⟩ := mem_image.mp h
    exact pack_mem (mem_product.mp u).1 (mem_product.mp u).2
  have j : Function.Injective pack := Function.LeftInverse.injective unpack_pack
  calc
    _ = ∑ r ∈ S ×ˢ S, price (pack r) := by
      rw [sum_product]
      exact sum_congr rfl fun a h => sum_congr rfl fun b _ => price_pack (mem_Icc.mp h).1 b
    _ = ∑ t ∈ (S ×ˢ S).image pack, price t := (sum_image j.injOn).symm
    _ ≤ ∑ t ∈ S ×ˢ (S ×ˢ S), price t :=
      sum_le_sum_of_subset_of_nonneg t (fun _ _ _ => by unfold price; positivity)
    _ = _ := by
      simp only [price,sum_product,←mul_sum]
      rw [pow_succ',sq,sum_mul]
      exact sum_congr rfl fun a _ => by rw [sum_mul]

end Lh
end
end Erdos1189.Sieved.Meter.Spare
