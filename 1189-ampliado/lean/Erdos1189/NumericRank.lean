import Erdos1189.BuildMatrix
/-! A rank test on the grid, with exactly the same Boolean answer as the transfer. -/
namespace Erdos1189.Span
open Finset
variable {Z : Type} {a : Z → ℕ → ℚ} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {x y w : Chain ℚ Z}
variable {P Q L : Col} {F : List Col}

open Grid

def rejectAt (H U : Mask) (k r : ℕ) :=
  rejects (H.attach.sort (· ≤ ·)) (marks H) k r (U.sort (· ≤ ·))

theorem rejectAt_iff (H U : Mask) (k r : ℕ) :
    rejectAt H U k r = true ↔ exclude H U k r :=
  rejects_iff (fun _ => (mem_sort _).mpr (mem_attach _ _)) (sort_nodup _ _)

def available (H U : Mask) (k : ℕ) :=
  rejectAt H (U.erase 0) k k = false

instance (H U k) : Decidable (available H U k) := by unfold available; infer_instance

theorem available_iff {H : Mask} :
    available H U k ↔ ∃ S ⊆ U, S.card ≤ k ∧ Possible H S := by
  have v : ∀ i ∈ U.erase 0, 0 < i :=
    fun _ m => Nat.pos_of_ne_zero (mem_erase.mp m).1
  unfold available
  rw [← Bool.not_eq_true,rejectAt_iff,exclude_iff v,not_not]
  constructor
  · rintro ⟨S,h,t,g⟩
    exact ⟨S,h.trans (erase_subset ..),t,g⟩
  · rintro ⟨S,h,t,g⟩
    refine ⟨S,subset_erase.mpr ⟨h,?_⟩,t,g⟩
    obtain ⟨r,l,_⟩ := g
    exact fun m => (Nat.not_lt_zero _) (l _ m)

theorem available_eq {H : Mask} {J : Finset Cut} :
    available H U k = Scalar.feasible H U k i J :=
  propext (available_iff.trans Scalar.feasible_iff.symm)

end Erdos1189.Span
