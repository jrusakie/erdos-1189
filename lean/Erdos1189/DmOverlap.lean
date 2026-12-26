import Erdos1189.DmMean

namespace Erdos1189.Dense.GridMass
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b d i j k m n p q x B D K : ℕ} {u v w : BandSet}

/-! Estimate occupancy from below by counting all divisors in a band
and subtracting ordered coincidences. No independence is assumed. -/

theorem hit_union (n a i : ℕ) :
    (∑ p ∈ band n i, coin (p ∣ a)) ≤ coin (Hit n a i) +
      (∑ p ∈ band n i, ∑ q ∈ band n i, coin (p*q ∣ a)) := by
  by_cases h : Hit n a i
  · rw [coin_yes h]
    obtain ⟨q,m,r⟩ := h
    have e : (∑ p ∈ (band n i).erase q, coin (p ∣ a)) ≤
        ∑ p ∈ band n i, ∑ t ∈ band n i, coin (p*t ∣ a) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset q (band n i))
        fun _ _ _ => sum_nonneg fun _ _ => coin_nn _)
      refine sum_le_sum fun p l => ?_
      obtain ⟨b,g⟩ := mem_erase.mp l
      have c := (Nat.coprime_primes (band_mem.mp g).2 (band_mem.mp m).2).mpr b
      exact le_trans (coin_mono (fun w => c.mul_dvd_of_dvd_of_dvd w r))
        (single_le_sum (f:=fun t => coin (p*t ∣ a)) (fun _ _ => coin_nn _) m)
    rw [←add_sum_erase _ _ m,coin_yes r]
    exact add_le_add le_rfl e
  · have s : ∑ p ∈ band n i, coin (p ∣ a) = 0 := sum_eq_zero fun p m =>
      coin_no (fun r => h ⟨p,m,r⟩)
    rw [s]
    exact add_nonneg (coin_nn _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => coin_nn _)

def lower (n x i : ℕ) :=
  fee n i - fee n i ^ 2 - ((band n i).card:ℝ) * (x:ℝ)⁻¹

theorem avg_one_lower (u : 0 < x) (n i : ℕ) :
    lower n x i ≤ avg x (fun a => coin (Hit n a i)) := by
  have v := avg_mono (x:=x) (fun a _ => hit_union n a i)
  rw [avg_sum,avg_add,avg_sum] at v
  have g : (∑ p ∈ band n i, ((p:ℝ)⁻¹ - (x:ℝ)⁻¹)) ≤
      ∑ p ∈ band n i, avg x (fun a => coin (p ∣ a)) :=
    sum_le_sum fun p m => avg_divisor_ge u (band_mem.mp m).2.pos
  have h : (∑ p ∈ band n i, avg x (fun a => ∑ q ∈ band n i, coin (p*q ∣ a))) ≤
      fee n i ^ 2 := by
    rw [sq,fee,sum_mul]
    refine sum_le_sum fun p m => ?_
    rw [avg_sum,mul_sum]
    exact sum_le_sum fun q _ => (avg_divisor u (p*q)).trans_eq (by
      rw [Nat.cast_mul,mul_inv])
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at g
  unfold lower
  unfold fee at *
  linarith only [v,g,h]

end
end Erdos1189.Dense.GridMass
