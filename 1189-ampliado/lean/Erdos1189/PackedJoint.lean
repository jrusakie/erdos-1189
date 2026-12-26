import Erdos1189.PackedPrice
namespace Erdos1189.Packed
open Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}
variable {F : Device → Device} {P : Readout → Readout} {M N : Readout}

/-! There are verified compression routines for every size and
window. The identities hold for every such choice, also at ties. -/

variable {C : Passes}

theorem exact_spectrum (c : certified C) (k x : ℕ) :
    amount C k x < amount C k (x+1) ↔ x+1 ∈ largestModulus k := by
  rw [exact_at c,exact_at c,Orbit.jump]

theorem joint :
    ∃ C, certified C ∧ ∀ k,
      amount C k (3 * 2^(k-3)) = irreducibleCount k ∧
      (totalPrice C k : ℝ) = maxReciprocalSum k ∧
      ∀ _ : 5 ≤ k,
        realizes (winner C k) (marks C k) ∧ (winner C k).card = k ∧
        (∀ i ∈ winner C k, ∀ b : ℕ → ℤ, ∃ z : ℤ, ∀ m ∈ (winner C k).erase i,
          ¬ z ≡ b m [ZMOD m]) ∧
        IsLeast (largestModulus k) (Transport.Direct.height (winner C k)) ∧
        rule C k = some (erdos_1189.parts.ii.answer k).1 ∧
        IsGreatest (largestModulus k) (3 * 2^(k-3)) := by
  obtain ⟨C,c⟩ := available
  refine ⟨C,c,fun k => ⟨population c k,maximum_exact c k,fun h => ?_⟩⟩
  obtain ⟨a,b,t,l⟩ := answer c h
  exact ⟨a,b,t,l,returns c h,sharp_maximum k h⟩

end
end Erdos1189.Packed
