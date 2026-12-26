import Erdos1189.FkBlock
import Erdos1189.FiLow

/-! All low-rank supports from the fixed-list scans, including the
optional deletion, fit into two families on the final pool. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical

private theorem Fk.locate {k j : ℕ} {U A D : Mask}
    (s : U ⊆ Icc 1 (4*k)) (d : 3*U.card ≤ 4*k) (t : 200*threshold k < k)
    (r : 2 ≤ j) (b : 4*j ≤ U.card) (hj : A.card = j) (sub : D ⊆ U)
    (hd : k ≤ D.card ∨ D ⊆ Icc 2 (cutoff k)) (h : A ∈ outline k D) :
    A ⊆ shortPool k j U ∨ A ∈ pointed k j U := by
  rcases hd with large|small
  · obtain ⟨B,ha,hb⟩ := mem_outline.mp h
    rcases hb with p|⟨i,_,p|p|⟨C,_,_,rfl⟩⟩
    · exact .inl (short_prefix hj ha p sub (large.trans (Nat.le_add_right ..)))
    · exact .inl (short_prefix hj ha p (sdiff_subset.trans sub)
        (exterior_large i (sub.trans s) large))
    · exact .inr (in_pointed (by omega) hj
        ((single_bounds ha).1.trans (p.trans (block_mono sub))))
    have ext := exterior_large i (sub.trans s) large
    have le : (D \ block k D i).card ≤ A.card + 1 :=
      (card_le_card (subset_union_left (s₂ := C))).trans (single_bounds ha).2
    omega
  exact .inl ((included h).trans (small.trans subset_union_right))

theorem low_bound {k j : ℕ} {S : Finset Grid.Mask} {U : Grid.Mask}
    (c : U.card = Shell.stock k) (s : U ⊆ Icc 1 (4*k)) (d : 3*U.card ≤ 4*k)
    (t : 200*Grid.threshold k < k) (r : 2 ≤ j) (b : 4*j ≤ U.card)
    (h : ∀ A ∈ S, A.card = j ∧ ∃ D : Grid.Mask, D ⊆ U ∧
      (k ≤ D.card ∨ D ⊆ Icc 2 (cutoff k)) ∧ A ∈ outline k D) :
    S.card ≤ lowCost k j := by
  have sub : S ⊆ (Fk.shortPool k j U).powersetCard j ∪ Fk.pointed k j U := by
    intro A ha
    obtain ⟨hj,D,du,hd,ho⟩ := h A ha
    rcases Fk.locate s d t r b hj du hd ho with p|p
    · exact mem_union_left _ (mem_powersetCard.mpr ⟨p,hj⟩)
    exact mem_union_right _ p
  refine (card_le_card sub).trans ((card_union_le ..).trans ?_)
  rw [card_powersetCard,lowCost,← c]
  exact Nat.add_le_add (Nat.choose_le_choose _ (Fk.shortPool_card ..)) (Fk.pointed_card j s)

end Erdos1189.Fixed
