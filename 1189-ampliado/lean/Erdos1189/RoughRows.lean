import Erdos1189.Singles
/-! Tails outside the ordinary alphabet cost even less frequently at light steps. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Incidence
open Real
variable {N k n m i j r s B C h p : ℕ} {a b d : ℝ} {A H : Finset ℕ}
    {L : List (Place N)} {P Q Y : ℕ → Finset ℕ}
local instance (priority := high) (N : ℕ) : DecidableEq (Place N) := Classical.typeDecidableEq _

def remnant (L : List (Place N)) (i m : ℕ) := ∏ j ∈ after L i m, base j

def rough (L : List (Place N)) (H : Finset ℕ) (Y : ℕ → Finset ℕ) (i : ℕ) :=
  (Y i).filter fun m => remnant L i m ∉ tails (columns L i) H

theorem short_remnant (v : i < L.length) (e : after L i m ⊆ {L[i]}) (H : Finset ℕ) :
    remnant L i m ∈ tails (columns L i) H := by
  rw [columns_at v,remnant,tails]
  rcases (after L i m).eq_empty_or_nonempty with u|u
  · rw [u,prod_empty]; exact mem_insert_self _ _
  · rw [eq_of_subset_of_card_le e (by simpa using card_pos.mpr u),prod_singleton]
    exact mem_insert_of_mem (mem_insert_self _ _)

theorem rough_mem : m ∈ rough L H Y i ↔ m ∈ Y i ∧ remnant L i m ∉ tails (columns L i) H :=
  mem_filter

variable (R : Reading k r B C h A L P Q Y)
include R

theorem Reading.rough_picked (v : i < L.length) (u : m ∈ rough L H Y i) :
    m ∈ missed L P P i := by
  obtain ⟨e,g⟩ := rough_mem.mp u
  refine missed_mem.mpr ⟨?_,fun t => g (short_remnant v (R.unary v t).le H)⟩
  exact (chosen_or_complete R.alloc v e).resolve_right (fun t =>
    g (short_remnant v (complete_tail v t) H))

theorem Reading.rough_lt (v : i < L.length) (H : Finset ℕ) :
    (rough L H Y i).card < C :=
  (card_le_card (fun _ u => R.rough_picked v u)).trans_lt (R.missed_lt v)

theorem Reading.pair_tail (v : i < L.length) (u : m ∈ P i)
    (e : (after L i m).card = 2)
    (l : L[i] ∉ beacons L A h)
    (t : ¬lightPair (after L i) (Q i) h m) :
    remnant L i m ∈ tails (columns L i) (marked L A h) := by
  have g : ∃ x ∈ after L i m, heavy (after L i) (Q i) h x := by
    by_contra! w
    exact t ⟨e,w⟩
  obtain ⟨x,w,y⟩ := g
  have xh : x ∈ beacons L A h :=
    heavy_mem (mem_univ _) (R.steps.2.2 i v).1 y
  have q : L[i] ≠ x := fun t => l (t.symm ▸ xh)
  have f : after L i m = {L[i],x} := by
    have r : {L[i],x} ⊆ after L i m := insert_subset ((R.batch v).2.2.1 m u).1
      (singleton_subset_iff.mpr w)
    exact (eq_of_subset_of_card_le r (by simp [e,q])).symm
  rw [remnant,f,prod_insert (by simpa using q),prod_singleton,columns_at v,tails]
  exact mem_insert_of_mem (mem_insert_of_mem
    (mem_image.mpr ⟨_,mem_image_of_mem base xh,rfl⟩))

theorem Reading.rough_light (v : i < L.length) (l : L[i] ∉ beacons L A h) :
    (rough L (marked L A h) Y i).card < B := by
  have t := (R.batch v).2.2.2 1 ⟨by decide,fun _ y =>
    l (heavy_mem (mem_univ _) (R.steps.2.2 i v).1 y)⟩
  refine lt_of_le_of_lt (card_le_card ?_) (show _ < B from t)
  intro x u
  obtain ⟨e,g⟩ := missed_mem.mp (R.rough_picked v u)
  have o : 0 < (after L i x).card := card_pos.mpr ⟨_,((R.batch v).2.2.1 x e).1⟩
  have f : (after L i x).card ≠ 1 := fun q => g (single_iff.mpr ⟨e,q⟩)
  refine mem_filter.mpr ⟨e,?_⟩
  have z (y : (after L i x).card = 2) : lightPair (after L i) (Q i) h x :=
    by_contra fun b => (rough_mem.mp u).2 (R.pair_tail v e y l b)
  unfold tier
  split_ifs <;> first | omega | exact (by tauto)

end
end Erdos1189.Refined
