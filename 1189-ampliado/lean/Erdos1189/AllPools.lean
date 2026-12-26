import Erdos1189.Path
import Erdos1189.Windows

/-! All representations by period share the same asymptotic saving.
Even summing record counts over every subpool would fit the bound. -/
namespace Erdos1189.Grid
open Finset Filter
noncomputable section

def subtotal (G : Collection) (k : ℕ) :=
  ∑ U ∈ G, work (range (period U)) U k

def allPools (C k : ℕ) := subtotal (Icc 1 (C*k)).powerset k

theorem batch_finite_saving {k y C c : ℕ} (cp : 1 ≤ C)
    (hk : 3 ≤ k) (hc : Real.exp 1 ≤ (c:ℝ)) (hy : 2 ≤ y) (hl : 1 ≤ Real.log (y : ℝ))
    (hr : y * y^(16*C+1) ≤ width k) :
    allPools C k * y^(k/16) ≤ (2^C * (1280 * 16^C * C * c))^k * k.factorial := by
  unfold allPools subtotal
  rw [sum_mul]
  have ge := Nat.le_mul_of_pos_left k cp
  refine (sum_le_sum (fun U h => box_finite_saving _ (mem_powerset.mp h)
    hk ge le_rfl hc hy hl hr)).trans ?_
  rw [sum_const,smul_eq_mul,card_powerset,Nat.card_Icc,
    show C*k+1-1=C*k by omega,pow_mul,mul_pow (2^C),mul_assoc ((2^C)^k)]

theorem all_pools_saving (C D : ℕ) (cp : 1 ≤ C) :
    ∀ᶠ k : ℕ in atTop, allPools C k * D^k ≤ k.factorial := by
  filter_upwards [arbitrary_saving C (2^C*D)] with k h
  have ge := Nat.le_mul_of_pos_left k cp
  have test : allPools C k * (2^C*D)^k ≤
      ∑ _U ∈ (Icc 1 (C*k)).powerset, k.factorial := by
    unfold allPools subtotal
    rw [sum_mul]
    exact sum_le_sum (fun U m => h _ ge le_rfl U _ (mem_powerset.mp m))
  rw [sum_const,smul_eq_mul,card_powerset,Nat.card_Icc,
    show C*k+1-1=C*k by omega,pow_mul,mul_pow,mul_left_comm] at test
  exact Nat.le_of_mul_le_mul_left test (by positivity)

theorem subpools {x C k : ℕ} {G : Collection} (g : Transport.Adequate k x G)
    (hi : x ≤ C*k) : subtotal G k ≤ allPools C k := by
  unfold allPools subtotal
  apply sum_le_sum_of_subset
  intro U m
  apply mem_powerset.mpr
  intro d hd
  obtain ⟨le,u⟩ := mem_Icc.mp (g.1 U m hd)
  exact mem_Icc.mpr ⟨by omega,u.trans hi⟩

theorem window_saving (C D : ℕ) (cp : 1 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ x ≤ C*k,
      subtotal (Transport.widest (Transport.windows k x)) k * D^k ≤ k.factorial := by
  filter_upwards [all_pools_saving C D cp] with k h
  exact fun _ hx => (Nat.mul_le_mul_right _ (subpools
    (Transport.adequate_windows _ _).wide hx)).trans h

end
end Erdos1189.Grid
