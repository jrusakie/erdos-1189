import Erdos1189.LwSeen
import Erdos1189.FdBill

/-! The ambient mask D can be larger than the list of rows of the local
scan. All points, zones, marks and prefixes use the same family. -/
namespace Erdos1189.Sieved.Meter.Point
open Finset Grid Fixed

def label : Option ℕ → Mask
  | none => ∅
  | some d => {d}

def records (D : Mask) : Finset Mask :=
  (probes D ×ˢ probes D).image fun t => D \ (label t.1 ∪ label t.2)

theorem mem_records {D H : Mask} (s : H ⊆ D) (b : H.card ≤ 2) :
    D \ H ∈ records D := by
  rcases (show H.card = 0 ∨ H.card = 1 ∨ H.card = 2 by omega) with z | z | z
  · obtain rfl := card_eq_zero.mp z
    exact mem_image.mpr ⟨(none,none),by simp,by simp [label]⟩
  · obtain ⟨d,rfl⟩ := card_eq_one.mp z
    have m : d ∈ D := s (mem_singleton_self _)
    exact mem_image.mpr ⟨(some d,none),by simp [m],by simp [label]⟩
  obtain ⟨d,e,_,rfl⟩ := card_eq_two.mp z
  have m : d ∈ D := s (mem_insert_self ..)
  have n : e ∈ D := s (by simp)
  exact mem_image.mpr ⟨(some d,some e),by simp [m,n],by simp [label]⟩

theorem occurs {D : Mask} {ds : List ℕ} (h : ∀ i ∈ ds, i ∈ D) (z : ℕ) (a : Grid.Choice) :
    D \ seen z a ds ∈ records D := by
  obtain ⟨b,t⟩ := seen_spec z a ds
  exact mem_records (fun i m => h i (t i m).1) b

theorem records_card (D : Mask) : (records D).card ≤ (D.card+1)^2 := by
  have b : (probes D).card ≤ D.card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  unfold records
  refine card_image_le.trans ?_
  rw [card_product,sq]
  exact Nat.mul_le_mul b b

theorem bound {k : ℕ} {D : Mask} (l : 5 ≤ k) (s : D ⊆ finalStock k)
    (u : finalStock k ⊆ Icc 1 (4*k)) : (records D).card ≤ 25*k^2 := by
  have m := card_le_card (s.trans u)
  rw [Nat.card_Icc] at m
  have h : D.card + 1 ≤ 5*k := by omega
  exact (records_card D).trans ((Nat.pow_le_pow_left h 2).trans_eq (by ring))

end Erdos1189.Sieved.Meter.Point
