import Erdos1189.KzProof
import Erdos1189.KxBill

/-! The unpruned counter includes attempts later suppressed by a
flag. Thus the same majorant can be used to prepare either tree.
This is a weighted counting theorem. A choice of bit operations
realizing these weights is a separate argument in the supplement. -/
namespace Erdos1189.Sieved.Rate
open Finset Filter Real Grid Fixed Erdos1189.Dense
open scoped Classical
noncomputable section

def budget (k a : ℕ) := (Sieved.search k).2 + k^a * Exterior.special k

theorem exterior (B a q m L : ℕ) : ∀ᶠ k : ℕ in atTop,
    log k ^ B * ((L * budget k a:ℕ):ℝ) <
      (live (finalStock k) (k+q) m).card := by
  filter_upwards [winning B q m (2*L),Exterior.charged B a q m (2*L)] with k h e
  rw [budget,Nat.mul_add,Nat.cast_add,mul_add]
  rw [Nat.mul_assoc,Nat.cast_mul,Nat.cast_ofNat,mul_left_comm _ (2:ℝ)] at h e
  linarith only [h,e]

end
end Erdos1189.Sieved.Rate
