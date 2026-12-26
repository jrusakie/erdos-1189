import Erdos1189.IeScan
import Erdos1189.HiSearch

namespace Erdos1189.Rapid
open Finset Incidence

open Grid Transport.Direct

/-! No change in the selected optimal set or in the total charge.
The proof of equality applies to the complete search, including failures. -/

def search (k : ℕ) : Sieved.Record :=
  if 5 ≤ k then Sieved.climb test k (3 * 2^(k-3)) 1 else (none,0)

def minimum (k : ℕ) := (search k).1.map height

theorem search_eq : search = Sieved.search := by
  funext k
  rw [search,test_eq]
  rfl

theorem returns {k : ℕ} (h : 5 ≤ k) :
    ∃ A, (search k).1 = some A ∧ IsIrreducibleCoveringSet A ∧
      A.card = k ∧ IsLeast (largestModulus k) (height A) := by
  rw [search_eq]
  exact Sieved.returns h

theorem minimum_iff {k x : ℕ} : minimum k = some x ↔ IsLeast (largestModulus k) x := by
  rw [minimum,search_eq]
  exact Sieved.minimum_iff

theorem minimum_fc {k : ℕ} (h : 5 ≤ k) :
    minimum k = some (erdos_1189.parts.ii.answer k).1 := by
  rw [minimum,search_eq]
  exact Sieved.minimum_fc h

end Erdos1189.Rapid
