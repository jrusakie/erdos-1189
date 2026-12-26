import Erdos1189.HgWalk
import Erdos1189.GcScan

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

/-! The search does not consume any reference count. Its result
records the selected labels and a charge including all fixed-list
tests, even unsuccessful ones. Initial choices cover all root
kernels. At a split, one unit is counted for every kernel that does
not lead to a distinct admitted child. Those that do are charged
as nodes on entry. The recursion depth exceeds the available size. -/

def search (k : ℕ) : Record :=
  if 5 ≤ k then climb Gc.test k (3 * 2^(k-3)) 1 else (none,0)

def minimum (k : ℕ) := (search k).1.map height

attribute [local irreducible] climb

theorem returns (l : 5 ≤ k) :
    ∃ A, (search k).1 = some A ∧ IsIrreducibleCoveringSet A ∧
      A.card = k ∧ IsLeast (largestModulus k) (height A) := by
  have z := sharp_maximum k l
  have e : ∃ n, n ∈ largestModulus k := ⟨_,z.1⟩
  have h : IsLeast (largestModulus k) (Nat.find e) := ⟨Nat.find_spec e,fun _ m => Nat.find_min' e m⟩
  have r := z.2 h.1
  obtain ⟨A,b,t,c,y⟩ := climb_ok Gc.test_ok l h
    (show 1 ≤ _ from le_trans (by omega) (size_lower h.1)) (show _ < 1+3*2^(k-3) by omega)
  rw [search,ite_eq_left l]
  exact ⟨A,b,t,c,y.symm ▸ h⟩

theorem minimum_iff : minimum k = some x ↔ IsLeast (largestModulus k) x := by
  rcases lt_or_ge k 5 with l|l
  · simp only [minimum,search,ite_eq_right (not_le.mpr l),Option.map_none]
    refine iff_of_false (by simp) ?_
    rintro ⟨⟨D,s,c,_⟩,_⟩
    exact l.not_ge ((admissible_size k).mp ⟨D,s,c⟩)
  obtain ⟨A,t,_,_,m⟩ := returns l
  rw [minimum,t,Option.map_some,Option.some.injEq]
  exact ⟨fun h => h ▸ m,fun h => m.unique h⟩

theorem threshold : (∃ i ≤ x, minimum k = some i) ↔
    ∃ D : Mask, IsIrreducibleCoveringSet D ∧ D.card = k ∧ ∀ d ∈ D, d ≤ x := by
  constructor
  · rintro ⟨i,h,v⟩
    obtain ⟨D,t,c,g⟩ := (minimum_iff.mp v).1
    exact ⟨D,t,c,fun _ m => (g.2 m).trans h⟩
  rintro ⟨D,t,c,g⟩
  obtain ⟨A,_,_,_,m⟩ := returns ((admissible_size k).mp ⟨D,t,c⟩)
  exact ⟨_,(m.2 ⟨D,t,c,at_height t.1.nonempty⟩).trans (height_le g),minimum_iff.mpr m⟩

theorem minimum_fc (l : 5 ≤ k) :
    minimum k = some (erdos_1189.parts.ii.answer k).1 :=
  minimum_iff.mpr (Dense.answer_least l)

end Erdos1189.Sieved
