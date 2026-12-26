import Erdos1189.LbLower
import Erdos1189.LoLower

/-! A single executable function from k to a witness and three charges. -/
namespace Erdos1189.Sieved.Meter
open Finset Grid Fixed Transport Direct Filter
open scoped Classical

variable {k x : ℕ}

def search (k : ℕ) := Outer.search test k
def minimum (k : ℕ) := (search k).1.1.1.map height
def total (k : ℕ) :=
  let z := search k
  z.1.1.2 + z.2

theorem same (k : ℕ) : (search k).1 = Pruned.search k :=
  Outer.search_eq test test_votes k

theorem returns (l : 5 ≤ k) :
    ∃ A, (search k).1.1.1 = some A ∧ IsIrreducibleCoveringSet A ∧
      A.card = k ∧ IsLeast (largestModulus k) (height A) := by
  rw [same]
  exact Pruned.returns l

theorem minimum_iff : minimum k = some x ↔ IsLeast (largestModulus k) x := by
  rw [minimum,same]
  exact Pruned.minimum_iff

theorem minimum_fc (l : 5 ≤ k) :
    minimum k = some (erdos_1189.parts.ii.answer k).1 := by
  rw [minimum,same]
  exact Pruned.minimum_fc l

theorem threshold_iff : (∃ i ≤ x, minimum k = some i) ↔
    ∃ D : Mask, IsIrreducibleCoveringSet D ∧ D.card = k ∧ ∀ d ∈ D, d ≤ x := by
  rw [minimum,same]
  exact Pruned.threshold

/-- This lower bound applies to the actual charge in the same execution.
It is not a lower bound for other algorithms. -/
theorem literal :
    ∀ᶠ k : ℕ in atTop, (k+1).factorial ≤ (search k).2 * (12*width k)^k := by
  filter_upwards [eventually_ge_atTop 5,Fr.quota_eventually] with k l s
  obtain ⟨A,h,v,c,_⟩ := returns l
  have visit := Outer.search_visited test test_votes l h c
  have cost := Fr.band_product s v.1.1
  rw [c] at cost
  exact (raw_assignments v.1.1 c).trans (cost.trans
    (Nat.mul_le_mul_right _ ((test_leaf k A).trans visit)))

end Erdos1189.Sieved.Meter
