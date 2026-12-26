import Erdos1189.LtQuotient
import Erdos1189.LtLarge
import Erdos1189.LtPrice

/-! The three exceptions for choosing the least common multiple of
small divisors as the reserved modulus. -/
namespace Erdos1189.Sieved.Meter.Spare
open Finset Grid Fixed
open scoped Classical
noncomputable section

variable {X Y u g d B H : ℕ}

theorem exceptions (X u : ℕ) :
    ((Icc 1 X).filter (fun d => ¬ Ready d (2^(u^10)) (u^24))) ⊆
      leftSmall X (u^24) ∪ largeBase X u ∪ highFee X (2^(u^10)) (u^24) := by
  intro d hd
  obtain ⟨mem,bad⟩ := mem_filter.mp hd
  by_cases a : 2^(u^10) < base d ((u^24)^2)
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem,a⟩))
  by_cases b : 1/2 < fee d (2^(u^10)) (u^24)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem,b⟩)
  by_cases c : ∀ g : ℕ, 1 < g → g ∣ d / base d ((u^24)^2) → u^24 < g
  · exact (bad ⟨_,base_dvd _ _,le_of_not_gt a,c,le_of_not_gt b⟩).elim
  push Not at c
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem,c⟩))

theorem rare_from_counts
    (mom : ∀ X Y n : ℕ, Y ≤ 2^n →
      (∑ d ∈ Icc 1 X, (low d Y).card^2) ≤ X*(n+1)^3)
    (fees : ∀ X H B n : ℕ, 0 < B → H ≤ 2^n →
      (∑ d ∈ Icc 1 X, fee d H B) ≤ (X:ℝ)*(n+1)/B) :
    ∃ C : ℕ, ∀ X u : ℕ, 1 ≤ u →
      ((Icc 1 X).filter (fun d => ¬ Ready d (2^(u^10)) (u^24))).card * u^14 ≤ C * X := by
  refine ⟨1 + 48^2 * 49^3 + 4,?_⟩
  intro X u p
  have large := largeBase_bound p (mom X _ _ (cutoff_pow u))
  have feeCap := highFee_bound p (X:=X)
    (fees X _ _ (u^10) (pow_pos p 24) (le_refl _))
  have size := (card_le_card (exceptions X u)).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  refine (Nat.mul_le_mul_right (u^14) size).trans ?_
  rw [add_mul,add_mul,add_mul,add_mul,one_mul]
  exact Nat.add_le_add (Nat.add_le_add (leftSmall_bound X p) large) feeCap

end
end Erdos1189.Sieved.Meter.Spare
