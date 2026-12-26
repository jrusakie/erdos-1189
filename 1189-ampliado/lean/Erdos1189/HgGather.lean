import Erdos1189.HgSeal

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

/-! A charge includes one unit for each accepted node as well as
each individual call to the scanner there. Map the recursive function
once, using a multiset to keep the multiplicity of equal reports. -/

abbrev Packet := Collection × ℕ

def gather (T : Finset Rect) (go : Rect → Packet) : Packet :=
  let L := T.val.map go
  (best (L.bind fun p => p.1.val).toFinset, (L.map Prod.snd).sum)

theorem gather_first (T : Finset Rect) (go : Rect → Packet) :
    (gather T go).1 = best (T.biUnion fun B => (go B).1) := by
  simp only [gather]
  congr 1
  ext A
  rw [Multiset.mem_toFinset,Multiset.mem_bind,mem_biUnion]
  constructor
  · rintro ⟨p,h,u⟩
    obtain ⟨B,b,rfl⟩ := Multiset.mem_map.mp h
    exact ⟨B,b,u⟩
  rintro ⟨B,h,u⟩
  exact ⟨_,Multiset.mem_map.mpr ⟨B,h,rfl⟩,u⟩

theorem gather_pay (T : Finset Rect) (go : Rect → Packet) :
    (gather T go).2 = ∑ B ∈ T, (go B).2 := by
  simp only [gather,Multiset.map_map]
  rfl

theorem gather_some {T : Finset Rect} {go : Rect → Packet}
    (h : A ∈ (gather T go).1) :
    ∃ B ∈ T, A ∈ (go B).1 := by
  rw [gather_first] at h
  exact mem_biUnion.mp (best_OK h).1

theorem gather_exists {T : Finset Rect} {go : Rect → Packet}
    (h : B ∈ T) (v : (go B).1.Nonempty) : (gather T go).1.Nonempty := by
  rw [gather_first]
  obtain ⟨A,t⟩ := v
  obtain ⟨D,s,_⟩ := best_exists (mem_biUnion.mpr
    (show ∃ B ∈ T, A ∈ (go B).1 from ⟨B,h,t⟩))
  exact ⟨D,s⟩

end Erdos1189.Sieved
