import Erdos1189.LtPowers
import Mathlib.Data.Nat.Factorization.Basic

/-! A union bound over the possible residual factors. -/
namespace Erdos1189.Sieved.Meter.Spare
open Finset Grid Fixed
open scoped Classical
noncomputable section

variable {X Y u g d B H : ℕ}

def leftSmall (X B : ℕ) :=
  (Icc 1 X).filter fun d => ∃ g : ℕ, 1 < g ∧ g ∣ d / base d (B^2) ∧ g ≤ B

theorem leftSmall_count (X : ℕ) (p : 0 < B) :
    (leftSmall X B).card * B ≤ X := by
  let m (g : ℕ) := g^(Nat.log g (B^2)+1)
  let hits (g : ℕ) := (range X.succ).filter fun d => d ≠ 0 ∧ m g ∣ d
  have y : 0 < B^2 := pow_pos p _
  have sub : leftSmall X B ⊆ (Ioc 1 B).biUnion hits := by
    intro d hd
    obtain ⟨mem,g,hg,dv,le⟩ := mem_filter.mp hd
    obtain ⟨a,b⟩ := mem_Icc.mp mem
    exact mem_biUnion.mpr ⟨g,mem_Ioc.mpr ⟨hg,le⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,power_crosses hg y dv⟩⟩
  have each (g : ℕ) (hg : g ∈ Ioc 1 B) : (hits g).card ≤ X / (B^2) := by
    have big : B^2 < m g := Nat.lt_pow_succ_log_self (mem_Ioc.mp hg).1 _
    exact (Nat.card_multiples' X (m g)).le.trans (Nat.div_le_div_left big.le y)
  have size := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum each))
  rw [sum_const,smul_eq_mul,Nat.card_Ioc] at size
  calc
    _ ≤ (B * (X / (B^2))) * B :=
      Nat.mul_le_mul_right _ (size.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
    _ = B^2 * (X / (B^2)) := by rw [pow_two]; ac_rfl
    _ ≤ X := Nat.mul_div_le .. 

theorem leftSmall_bound (X : ℕ) (p : 1 ≤ u) :
    (leftSmall X (u^24)).card * u^14 ≤ X :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by decide : 14 ≤ 24))).trans
    (leftSmall_count X (pow_pos p _))

end
end Erdos1189.Sieved.Meter.Spare
