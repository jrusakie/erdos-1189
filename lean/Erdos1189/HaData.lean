import Erdos1189.ProfileCore

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

/-! The comparison family tests the simultaneous prime-power
multiplicities within each proposed list, in addition to the membership
test on each individual label. Its ranks are for analysis only. -/

def Stable (D : Mask) := D = Profile.peel D

def level (U : Mask) (j : ℕ) :=
  (U.powersetCard j).filter fun D => D = Profile.peel D

def layers (U : Mask) (j : ℕ) :=
  U.powerset.filter fun D => j ≤ D.card ∧ D = Profile.peel D

def Room (U : Mask) (k : ℕ) :=
  ∀ D ⊆ U, Stable D → ∃ A ⊆ D, 2 * A.card ≤ k ∧
    ∀ B : Mask, A ⊆ B → B ⊆ D → Stable B

variable {U A B D : Mask} {j : ℕ}

theorem mem_level : D ∈ level U j ↔ D ⊆ U ∧ D.card = j ∧ Stable D := by
  simp only [level,Stable,mem_filter,mem_powersetCard,and_assoc]

theorem mem_layers : D ∈ layers U j ↔ D ⊆ U ∧ j ≤ D.card ∧ Stable D := by
  simp only [layers,Stable,mem_filter,mem_powerset]

theorem Stable.union (a : Stable A) (b : Stable B) : Stable (A ∪ B) := by
  unfold Stable at *
  apply Subset.antisymm _ (Profile.fewer _)
  exact union_subset (Subset.trans (le_of_eq a) (Profile.monotone subset_union_left))
    (Subset.trans (le_of_eq b) (Profile.monotone subset_union_right))

end Erdos1189.Sieved
