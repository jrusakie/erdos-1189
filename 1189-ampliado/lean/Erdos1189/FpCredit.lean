import Erdos1189.FdBill

/-! Charge a binary split to its new right endpoint. Strict subinterval
budgets reserve this endpoint for the split which created it. -/
namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k x n m q b : ℕ} {R D A U G : Mask} {B : Rect}
variable {f : Probe}

namespace Fp

def reserve (k q b : ℕ) (U R D : Mask) :=
  ((band R D).erase D).filter (possible k q b U)

def credit (k q b : ℕ) (U R D : Mask) :=
  3 + 8 * (reserve k q b U R D).card

theorem mem_reserve :
    A ∈ reserve k q b U R D ↔ (A ≠ D ∧ R ⊆ A ∧ A ⊆ D) ∧ possible k q b U A := by
  simp only [reserve,mem_filter,mem_erase,mem_band]

theorem pay_split {d : ℕ} (j : R ⊆ D) (e : d ∈ D) (r : d ∉ R)
    (h : possible k q b U (D.erase d)) :
    credit k q b U (insert d R) D + credit k q b U R (D.erase d) + 5 ≤
      credit k q b U R D := by
  let L := reserve k q b U (insert d R) D
  let H := reserve k q b U R (D.erase d)
  let C := reserve k q b U R D
  have v : D.erase d ∈ C := mem_reserve.mpr
    ⟨⟨fun z => notMem_erase _ _ (z.symm ▸ e),subset_erase.mpr ⟨j,r⟩,erase_subset ..⟩,h⟩
  have dis : Disjoint L H := by
    refine disjoint_left.mpr fun A a c => ?_
    have l := (mem_reserve.mp a).1.2.1 (mem_insert_self _ _)
    exact notMem_erase _ _ ((mem_reserve.mp c).1.2.2 l)
  have sub : L ∪ H ⊆ C.erase (D.erase d) := by
    intro A a
    rcases mem_union.mp a with u|u
    · obtain ⟨⟨ne,s,t⟩,p⟩ := mem_reserve.mp u
      have z := s (mem_insert_self _ _)
      exact mem_erase.mpr ⟨fun i => notMem_erase _ _ (i ▸ z),
        mem_reserve.mpr ⟨⟨ne,(subset_insert _ _).trans s,t⟩,p⟩⟩
    · obtain ⟨⟨ne,s,t⟩,p⟩ := mem_reserve.mp u
      exact mem_erase.mpr ⟨ne,mem_reserve.mpr ⟨⟨fun i =>
        notMem_erase _ _ (t (i.symm ▸ e)),s,t.trans (erase_subset ..)⟩,p⟩⟩
  have a := card_le_card sub
  rw [card_union_of_disjoint dis] at a
  have u := card_erase_add_one v
  change (3+8*L.card) + (3+8*H.card) + 5 ≤ (3+8*C.card)
  omega

end Fp

end
end Erdos1189.Fixed
