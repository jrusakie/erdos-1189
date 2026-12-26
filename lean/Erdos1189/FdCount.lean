import Erdos1189.FdData
import Erdos1189.ShellComplete

namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

/-! This bound is for analysis only. No small-label threshold depending
on q is used in the decision rule. -/
def possible (k q b : ℕ) (U D : Mask) : Prop :=
  k ≤ D.card ∧ ((Icc 2 b \ D).card < q →
    U \ D ⊆ Icc 2 (cutoff k) ∨ k + 9 * cutoff k ≤ D.card)

def cap (k q b : ℕ) (U : Mask) :=
  ∑ D ∈ U.powerset.filter (possible k q b U), (D.card+2-k)

end
end Erdos1189.Fixed
