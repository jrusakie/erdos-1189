import Erdos1189.DmAbundant
import Erdos1189.DaInitial
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

namespace Erdos1189.Dense.Early
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {S : Scope} {a b k i J n : ℕ}

/-! Keep the smallest primes. Their mean reciprocal is at least the
mean reciprocal of the whole band. -/

theorem smaller (h : k ≤ S.card) (e : a ∈ first S k) (v : b ∈ S \ first S k) :
    a ≤ b := by
  obtain ⟨p,m,rfl⟩ := (first_iff h).mp e
  obtain ⟨r,g⟩ := Finset.mem_sdiff.mp v
  obtain ⟨q,y⟩ := (S.orderIsoOfFin rfl).surjective ⟨b,r⟩
  have t : S.orderEmbOfFin rfl q = b := congrArg Subtype.val y
  have z : k ≤ q.val := le_of_not_gt fun f => g ((first_iff h).mpr ⟨q,f,t⟩)
  exact ((S.orderEmbOfFin rfl).monotone (show p ≤ q from m.le.trans z)).trans_eq t

def total (S : Scope) := ∑ p ∈ S, (p:ℝ)⁻¹

theorem total_nn (S : Scope) : 0 ≤ total S := sum_nonneg fun _ _ => by positivity

theorem total_upper (h : k ≤ S.card) : total (first S k) ≤ total S :=
  sum_le_sum_of_subset_of_nonneg (first_subset h) (fun _ _ _ => by positivity)

theorem total_prop (h : k ≤ S.card) (v : ∀ a ∈ S, 0 < a) :
    (k:ℝ) * total S ≤ (S.card:ℝ) * total (first S k) := by
  have q (b : ℕ) (u : b ∈ S \ first S k) : (k:ℝ) * (b:ℝ)⁻¹ ≤ total (first S k) := by
    conv_lhs => lhs; rw [←first_card h]
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun a e =>
      inv_anti₀ (Nat.cast_pos.mpr (v a (first_subset h e))) (Nat.cast_le.mpr (smaller h e u))
  have g := sum_le_sum q
  rw [←mul_sum,sum_const,card_sdiff_of_subset (first_subset h),first_card h,
    nsmul_eq_mul,Nat.cast_sub h] at g
  have b : total (S \ first S k) + total (first S k) = total S := sum_sdiff (first_subset h)
  change (k:ℝ) * total (S \ first S k) ≤ _ at g
  rw [←b]
  linarith only [g]

def baseSize (J n i : ℕ) := Nat.nthRoot J (band n i).card
def kept (J n i : ℕ) := first (band n i) ((baseSize J n i)^J)

theorem base_pow (h : 0 < J) (n i : ℕ) : baseSize J n i ^ J ≤ (band n i).card :=
  (Nat.le_nthRoot_iff h.ne').mp le_rfl

theorem kept_lower (h : 0 < J) (n i : ℕ) :
    ((baseSize J n i:ℝ) / ((baseSize J n i:ℝ)+1))^J * total (band n i) ≤
      total (kept J n i) := by
  let m := baseSize J n i
  have q : ((band n i).card:ℝ) ≤ ((m:ℝ)+1)^J := by
    exact_mod_cast (Nat.lt_pow_nthRoot_add_one h.ne' (band n i).card).le
  have g := total_prop (base_pow h n i) (fun _ u => (mem_filter.mp u).2.pos)
  rw [Nat.cast_pow] at g
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (total (kept J n i))]
  exact g.trans (mul_le_mul_of_nonneg_right q (total_nn _))

end
end Erdos1189.Dense.Early
