import Erdos1189.PivotRoutine
import Erdos1189.PackedJoint
namespace Erdos1189.Pivot
open Finset Matrix Erdos1189.Register Erdos1189.Hankel
noncomputable section
open scoped Classical
variable {K α ι : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Instantiation for the rational rule, including the last
compression after elimination of the cyclic coordinates. -/

open Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Tape Erdos1189.Indicator

def passes : Packed.Passes where
  digits k x := reduce Packed.alphabet (sites k x) (fun _ => (0,0)) k
  bits k x := reduce Packed.binarySet (sites k x) (fun _ => 0) k

theorem site_ceiling {x : ℕ} (h : i ∈ sites k x) : i ≤ x := by
  have g : i ∈ Profile.core k x := (mem_sort _).mp h
  exact (mem_Icc.mp (mem_filter.mp (Profile.contained _ _ g)).1).2

theorem ready : Packed.certified passes := by
  intro k x
  obtain ⟨e,b,_⟩ := site_ok k x
  constructor
  · apply implements
    · exact e
    · intro i m
      simp [Packed.alphabet,digit,Orbit.size b m]
    · intro i m
      simpa [Packed.alphabet,digit] using Nat.mul_le_mul_left 2 (Nat.le_succ_of_le (site_ceiling m))
    omega
  apply implements
  · exact e
  · simp [Packed.binarySet]
  · simp [Packed.binarySet]
  decide

theorem joint (k : ℕ) :
    Packed.amount passes k (3 * 2^(k-3)) = irreducibleCount k ∧
    (Packed.totalPrice passes k : ℝ) = maxReciprocalSum k ∧
    ∀ _ : 5 ≤ k,
      Orbit.realizes (Packed.winner passes k) (Packed.marks passes k) ∧
      (Packed.winner passes k).card = k ∧
      (∀ i ∈ Packed.winner passes k, ∀ b : ℕ → ℤ, ∃ z : ℤ,
        ∀ m ∈ (Packed.winner passes k).erase i, ¬ z ≡ b m [ZMOD m]) ∧
      IsLeast (largestModulus k) (Transport.Direct.height (Packed.winner passes k)) ∧
      Packed.rule passes k = some (erdos_1189.parts.ii.answer k).1 ∧
      IsGreatest (largestModulus k) (3 * 2^(k-3)) := by
  refine ⟨Packed.population ready k,Packed.maximum_exact ready k,fun h => ?_⟩
  obtain ⟨a,b,t,l⟩ := Packed.answer ready h
  exact ⟨a,b,t,l,Packed.returns ready h,sharp_maximum k h⟩

end
end Erdos1189.Pivot
