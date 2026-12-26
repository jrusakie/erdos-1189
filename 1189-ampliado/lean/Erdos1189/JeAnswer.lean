import Erdos1189.JeRun
import Erdos1189.HiAnswer

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

namespace Pruned
open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

/-! The selected set itself is unchanged, and the total charge
only decreases. Correctness is independent of the savings estimate. -/

theorem returns (l : 5 ≤ k) :
    ∃ A, (search k).1.1 = some A ∧ IsIrreducibleCoveringSet A ∧
      A.card = k ∧ IsLeast (largestModulus k) (height A) := by
  rw [(search_le k).1]
  exact Sieved.returns l

theorem minimum_iff : minimum k = some x ↔ IsLeast (largestModulus k) x := by
  rw [minimum,(search_le k).1]
  exact Sieved.minimum_iff

theorem threshold : (∃ i ≤ x, minimum k = some i) ↔
    ∃ D : Mask, IsIrreducibleCoveringSet D ∧ D.card = k ∧ ∀ d ∈ D, d ≤ x := by
  simp only [minimum,(search_le k).1]
  exact Sieved.threshold

theorem minimum_fc (l : 5 ≤ k) :
    minimum k = some (erdos_1189.parts.ii.answer k).1 := by
  rw [minimum,(search_le k).1]
  exact Sieved.minimum_fc l

open Filter

theorem stable_saving (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      L * (search k).1.2 < (level (finalStock k) (k+q)).card := by
  filter_upwards [Sieved.stable_saving q L] with k h
  exact (Nat.mul_le_mul_left _ (search_le k).2).trans_lt h

theorem live_saving (q m L : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      L * (search k).1.2 < (live (finalStock k) (k+q) m).card := by
  filter_upwards [Sieved.live_saving q m L] with k h
  exact (Nat.mul_le_mul_left _ (search_le k).2).trans_lt h

end Pruned

end Erdos1189.Sieved
