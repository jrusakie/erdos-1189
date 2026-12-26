import Erdos1189.HaData
import Erdos1189.FdStep

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

/-! The largest stable subset is computed, never looked up. Each
application uses at most the initial number of labels in peel rounds. -/

def kernel (D : Mask) : Mask := Profile.prune D.card D

theorem shrink (D : Mask) : kernel D ⊆ D :=
  (Profile.interval (T := ∅) (by simp [Profile.peel]) (empty_subset _) _).2

theorem closed (D : Mask) : Stable (kernel D) := Profile.fixed_point le_rfl

theorem preserve (w : IsIrreducibleCoveringSet A) (s : A ⊆ D) : A ⊆ kernel D :=
  (Profile.interval (Profile.inside_irreducible w) s _).1

def shrinkTo (R S : Mask) : Rect := (R, kernel S)

def admitted (k : ℕ) (B : Rect) := valid k B.1 B.2

instance (k : ℕ) (B : Rect) : Decidable (admitted k B) := by
  unfold admitted
  infer_instance

def interior (B : Rect) := band B.1 B.2

def faced (k : ℕ) (R D : Mask) := front k D ⊆ R

def Good (k : ℕ) (R D : Mask) := valid k R D ∧ Stable D ∧ faced k R D

theorem valid_shrink (w : IsIrreducibleCoveringSet A) (c : A.card = k)
    (r : R ⊆ A) (s : A ⊆ S) : admitted k (shrinkTo R S) := by
  have t := preserve w s
  exact ⟨r.trans t,(card_le_card r).trans c.le,c.ge.trans (card_le_card t)⟩

theorem inter_shrink (h : A ∈ interior (shrinkTo R S)) : R ⊆ A ∧ A ⊆ S :=
  ⟨(mem_band.mp h).1,(mem_band.mp h).2.trans (shrink _)⟩

theorem face_mono (a : faced k R D) (s : H ⊆ D) (r : R ⊆ S) : faced k S H :=
  Subset.trans (inter_subset_inter s Subset.rfl) (a.trans r)

end Erdos1189.Sieved
