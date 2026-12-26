import Erdos1189.IdLeaf
import Erdos1189.IbData
import Erdos1189.FaAnswers
import Mathlib.Data.Nat.Pairing

namespace Erdos1189.Rapid
open Finset Incidence

open Grid Fixed

def number {L : ℕ} (j : Place L) : ℕ := Nat.pair j.1.val j.2.val

theorem number_injective (L : ℕ) : Function.Injective (@number L) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ e
  obtain ⟨a,b⟩ := Nat.pair_eq_pair.mp e
  have g : p = q := Subtype.ext a
  subst q
  exact congrArg (Sigma.mk p) (Fin.ext b)

def first {L : ℕ} (E : Finset (Place L)) (h : E.Nonempty) : ↥E := by
  letI : LinearOrder (Place L) := LinearOrder.lift' number (number_injective L)
  exact ⟨E.min' h,min'_mem E h⟩

def shortcut (n : ℕ) (D : Mask) :=
  let L := period D
  let U := (univ : Finset (Place L))
  reduce (labels L) first (leaf (labels L) (probes D) n) U.card
    (support L) U D (kept D)

end Erdos1189.Rapid
