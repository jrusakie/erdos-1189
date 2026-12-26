import Erdos1189.DigitBridge
import Erdos1189.DeficitPrice

namespace Erdos1189.Rapid
open Finset Incidence

/-!
A batch has one ambient family A and one subfamily B y for each requested
flag y. An optional solver can decline before constructing any large product.
-/
abbrev Batch (J Y : Type) :=
  {I : Type} → [DecidableEq I] → (I → Finset J) → Finset J → Finset I →
    (Y → Finset I) → Option (Finset Y)

variable {J Y : Type}

def Exact (D : J → Finset ℕ) (F : Finset Y) (f : Batch J Y) :=
  ∀ {I : Type} [DecidableEq I] (S : I → Finset J) (U : Finset J) (A : Finset I)
    (B : Y → Finset I), (∀ y ∈ F, B y ⊆ A) →
    ∀ V, f S U A B = some V → ∀ y, y ∈ V ↔ y ∈ F ∧ Win D S U (B y)

end Erdos1189.Rapid
