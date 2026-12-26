import Erdos1189.KlScale

/-! A uniform version of Dl.band_gain, sufficient for a varying
number of prime factors in tags. -/
namespace Erdos1189.Dense.Kl
open Finset Filter Real
open scoped Classical
noncomputable section

variable {S T M R : Scope} {n t p q H D s : ℕ}

theorem uniform_gain : ∀ᶠ s : ℕ in atTop, ∀ J : ℕ, J ≤ s.sqrt →
    (32^(s+2))^J ≤ 32^s * (Supply.band 32 s).card.choose J := by
  obtain ⟨s₀,full⟩ := Supply.blocks
  obtain ⟨r₀,room⟩ := eventually_atTop.1 (Dl.absorb (32^2*2) 4)
  filter_upwards [eventually_ge_atTop s₀, Dl.absorb 2 2, eventually_ge_atTop (r₀^2)]
    with s hs size hn
  intro J hj
  let L := (Supply.band 32 s).card
  have rich : 32^s ≤ (s+1)*L := full _ hs
  have a : J ≤ s := hj.trans (Nat.sqrt_le_self _)
  have hl : 2*J ≤ L := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos s)
    refine le_trans ?_ (size.trans rich)
    rw [pow_two, mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have extra : 32^2*2 * (s+1)*J ≤ 32^s.sqrt := by
    have t : s+1 ≤ (s.sqrt+1)^2 := Nat.lt_succ_sqrt' _
    calc
      _ ≤ 32^2*2 * (s.sqrt+1)^2 * (s.sqrt+1)^2 := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ t) ((Nat.le_succ_of_le a).trans t)
      _ = 32^2*2 * (s.sqrt+1)^4 := by ring
      _ ≤ _ := room _ (Nat.le_sqrt'.mpr hn)
  have he : 32^(s+2) ≤ (32^2*2)*(s+1)*(L+1-J) := by
    calc
      _ = 32^2 * 32^s := by rw [pow_add,mul_comm]
      _ ≤ 32^2 * ((s+1)*L) := Nat.mul_le_mul_left _ rich
      _ ≤ 32^2 * ((s+1)*(2*(L+1-J))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have hd : (L+1-J)^J ≤ J^J * L.choose J := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.factorial_le_pow J))
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial _ _
  calc
    _ ≤ ((32^2*2)*(s+1)*(L+1-J))^J := Nat.pow_le_pow_left he _
    _ = ((32^2*2)*(s+1))^J * (L+1-J)^J := mul_pow _ _ _
    _ ≤ ((32^2*2)*(s+1))^J * (J^J * L.choose J) := Nat.mul_le_mul_left _ hd
    _ = ((32^2*2)*(s+1)*J)^J * L.choose J := by rw [←mul_assoc, ←mul_pow]
    _ ≤ (32^s.sqrt)^J * L.choose J := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left extra J)
    _ ≤ _ := by
      rw [←pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul_left _ hj).trans (Nat.sqrt_le _)))
end
end Erdos1189.Dense.Kl
