import Erdos1189.GcScan
import Erdos1189.GbStream
import Erdos1189.FqAnswer

namespace Erdos1189.Fixed.Gc
open Finset Grid
open scoped Classical

/-! The executable rule returns a minimizing list. The equality below
is on the list itself, not just its height. -/

variable {k x : ℕ}

def run (k : ℕ) :=
  if 5 ≤ k then Gb.stream test k (3 * 2^(k-3)) 1 else none

def minimum (k : ℕ) := (run k).map Transport.Direct.height

theorem run_eq (k : ℕ) : run k = (execute k).1.1 := by
  simp only [run,test_eq,Gb.stream_eq,execute]
  split <;> rfl

theorem minimum_eq : minimum = value := by
  funext k
  rw [minimum,run_eq,value]

theorem returns (l : 5 ≤ k) :
    ∃ A, run k = some A ∧ IsIrreducibleCoveringSet A ∧ A.card = k ∧
      IsLeast (largestModulus k) (Transport.Direct.height A) := by
  rw [run_eq]
  exact optimum l

theorem minimum_iff : minimum k = some x ↔ IsLeast (largestModulus k) x := by
  rw [minimum_eq,value_iff]

theorem minimum_fc (l : 5 ≤ k) :
    minimum k = some (erdos_1189.parts.ii.answer k).1 := by
  rw [minimum_eq,value_fc l]

end Erdos1189.Fixed.Gc
