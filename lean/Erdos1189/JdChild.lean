import Erdos1189.JcFail

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

namespace Pruned
open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

/-! The filter applies before constructing any child. Retained
children use *all* earlier labels in G, including skipped pivots. -/
def kept (k : ℕ) (G R D P : Mask) : Finset Rect :=
  ((pivots k G R D ∩ P).image (branch G R D)).filter (admitted k)

theorem kept_spec (t : FixedTest f) (l : 5 ≤ k) (v : ∀ i ∈ D, 1 < i)
    (r : Good k R D) (z : (gate f k D).1.1 = some G) :
    B ∈ kept k G R D (gate f k D).2.1 ↔
      B ∈ forks k G R D ∧ (Fixed.edge k < D.card ∨ IsCoveringSet B.2) := by
  have a := z
  rw [gate_eq r.1.2.2] at a
  have s := (node_some t l v r.1.2.2 a).1
  rw [← pivots_eq (R:=R) s v]
  constructor
  · intro h
    obtain ⟨i,u⟩ := mem_filter.mp h
    obtain ⟨d,y,rfl⟩ := mem_image.mp i
    obtain ⟨p,q⟩ := mem_inter.mp y
    exact ⟨mem_filter.mpr ⟨mem_image.mpr ⟨d,p,rfl⟩,u⟩,
      (suitable t v r z s (Ja.mem_pivots.mp p).2.1).mp q⟩
  rintro ⟨h,w⟩
  obtain ⟨i,u⟩ := mem_filter.mp h
  obtain ⟨d,y,rfl⟩ := mem_image.mp i
  exact mem_filter.mpr ⟨mem_image.mpr ⟨d,mem_inter.mpr ⟨y,
    (suitable t v r z s (Ja.mem_pivots.mp y).2.1).mpr w⟩,rfl⟩,u⟩

theorem kept_answer (t : FixedTest f) (l : 5 ≤ k) (v : ∀ i ∈ D, 1 < i)
    (r : Good k R D) (z : (gate f k D).1.1 = some G)
    (b : B ∈ forks k G R D) (h : A ∈ (visit f k n B.1 B.2).1) :
    B ∈ kept k G R D (gate f k D).2.1 := by
  have a := z
  rw [gate_eq r.1.2.2] at a
  have s := (node_some t l v r.1.2.2 a).1
  have u : ∀ i ∈ B.2, 1 < i := fun i m => v i ((fork_sub s b).2.1 m)
  obtain ⟨w,_,e⟩ := visit_ok t l u (fork_good r.2.2 b) h
  exact (kept_spec t l v r z).mpr ⟨b,Or.inr (extend_cover w.1 u e)⟩

theorem kept_gap (s : G ⊆ D) (v : ∀ i ∈ D, 1 < i) (P : Mask) :
    (pivots k G R D ∩ P).card - (kept k G R D P).card ≤
      (pivots k G R D).card - (forks k G R D).card := by
  let T := pivots k G R D
  have u : forks k G R D ⊆
      kept k G R D P ∪ ((T \ (T ∩ P)).image (branch G R D)) := by
    rw [← pivots_eq s v]
    intro B h
    obtain ⟨i,y⟩ := mem_filter.mp h
    obtain ⟨d,m,rfl⟩ := mem_image.mp i
    by_cases q : d ∈ T ∩ P
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr ⟨d,q,rfl⟩,y⟩)
    exact mem_union_right _ (mem_image.mpr ⟨d,mem_sdiff.mpr ⟨m,q⟩,rfl⟩)
  have e := (card_le_card u).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  have g : T ∩ P ⊆ T := inter_subset_left
  rw [card_sdiff_of_subset g] at e
  have a := card_le_card g
  change (T ∩ P).card - _ ≤ T.card - _
  omega

end Pruned

end Erdos1189.Sieved
