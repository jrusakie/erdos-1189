import Erdos1189.HgRoot
import Erdos1189.HgFork

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

/-! The maximum is fixed. Distinct visits have disjoint domains,
or are nested with strictly decreasing upper lists. -/

theorem fork_sum (r : R ⊆ D) (s : G ⊆ D) (w : Mask → ℕ) (k : ℕ) :
    w D + ∑ B ∈ forks k G R D, ∑ V ∈ interior B, w V ≤
      ∑ V ∈ band R D, w V := by
  let Z := (forks k G R D).biUnion interior
  have t : Z ⊆ (band R D).erase D := by
    intro A a
    obtain ⟨B,b,i⟩ := mem_biUnion.mp a
    obtain ⟨u,v⟩ := mem_band.mp i
    obtain ⟨p,h,j⟩ := fork_sub s b
    exact mem_erase.mpr ⟨fun e => j (e ▸ v),mem_band.mpr ⟨p.trans u,v.trans h⟩⟩
  have n : D ∉ Z := fun e => (mem_erase.mp (t e)).1 rfl
  have h : insert D Z ⊆ band R D := insert_subset
    (mem_band.mpr ⟨r,Subset.rfl⟩) (t.trans (erase_subset _ _))
  rw [←sum_biUnion (fork_disjoint k G R D),← sum_insert n]
  exact sum_le_sum_of_subset h

def shelf (U : Mask) (x : ℕ) := U.powerset.filter fun A => height A = x
def above (U : Mask) (x : ℕ) := U.powerset.filter fun A => x ≤ height A

theorem start_sum (s : Hull.stockAt x ⊆ U) (w : Mask → ℕ) (k : ℕ) :
    ∑ B ∈ starts k x (Hull.stockAt x), ∑ V ∈ interior B, w V ≤
      ∑ V ∈ shelf U x, w V := by
  rw [←sum_biUnion (start_disjoint k x (Hull.stockAt x))]
  apply sum_le_sum_of_subset
  intro A a
  obtain ⟨B,b,i⟩ := mem_biUnion.mp a
  obtain ⟨u,v⟩ := mem_band.mp i
  obtain ⟨m,h⟩ := start_sub b
  exact mem_filter.mpr ⟨mem_powerset.mpr (v.trans (h.trans s)),
    le_antisymm (height_le fun _ d => (mem_Icc.mp (mem_filter.mp (h (v d))).1).2)
      (below_height (u m))⟩

theorem shelf_sum (U : Mask) (w : Mask → ℕ) (x : ℕ) :
    (∑ V ∈ shelf U x, w V) + ∑ V ∈ above U (x+1), w V ≤
      ∑ V ∈ above U x, w V := by
  have d : Disjoint (shelf U x) (above U (x+1)) := by
    apply disjoint_left.mpr
    intro i a b
    have := (mem_filter.mp a).2
    have := (mem_filter.mp b).2
    omega
  rw [← sum_union d]
  apply sum_le_sum_of_subset
  intro i h
  rcases mem_union.mp h with e|e
  · exact mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.ge⟩
  exact mem_filter.mpr ⟨(mem_filter.mp e).1,le_trans (Nat.le_succ _) (mem_filter.mp e).2⟩

end Erdos1189.Sieved
