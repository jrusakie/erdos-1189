import Erdos1189.Premature

/-! A worked matching decomposition. No enumeration of choices of marks. -/
namespace Erdos1189.Small
open Finset Grid Transport

def leftSix : Mask := {2,3,6,8,12,24}

def aLeft : Choice
  | 2 => 1 | 6 => 2 | 12 => 10 | 24 => 4 | _ => 0

theorem okLeft : IsCoveringSet leftSix := by
  apply (period_iff (U:=leftSix) (by decide) (Subset.refl _)).mp
  refine ⟨aLeft,?_,?_⟩
  · unfold Regular; decide
  · unfold Solves
    rw [show period leftSix = 24 by decide]
    decide +kernel

/-- Two coprime labels 3 and 4 waste two points per period 24. -/
theorem six_no_two : ¬ IsCoveringSet (small.erase 2) := by
  intro h
  obtain ⟨a,r,c⟩ := (period_iff (U:=small) (by decide) (erase_subset _ _)).mpr h
  rw [show period small = 24 by decide] at c
  let I := fun d => ink (range 24) d (a d)
  have f : ∀ i ∈ range 3, ∀ j ∈ range 4,
      (ink (range 24) 3 i ∪ ink (range 24) 4 j).card ≤ 12 := by decide +kernel
  have g : (I 3 ∪ I 4).card ≤ 12 :=
    f _ (mem_range.mpr (r 3 (by decide))) _ (mem_range.mpr (r 4 (by decide)))
  have F : ∀ d ∈ ({6,8,12,24} : Mask), ∀ j ∈ range d,
      (ink (range 24) d j).card ≤ 24/d := by decide +kernel
  have z (d : ℕ) (u : d ∈ ({6,8,12,24} : Mask)) (v : d ∈ small.erase 2) :
      (I d).card ≤ 24/d := F d u _ (mem_range.mpr (r d v))
  have sub : range 24 ⊆ I 3 ∪ I 4 ∪ I 6 ∪ I 8 ∪ I 12 ∪ I 24 := by
    intro w m
    obtain ⟨d,h,e⟩ := c w m
    have mem : w ∈ I d := mem_filter.mpr ⟨m,e⟩
    rw [show small.erase 2 = ({3,4,6,8,12,24} : Mask) by decide] at h
    simp only [mem_insert,mem_singleton] at h
    simp only [mem_union]
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> tauto
  have add {A B : Mask} {i j : ℕ} (a : A.card ≤ i) (b : B.card ≤ j) :
      (A ∪ B).card ≤ i+j := (card_union_le _ _).trans (Nat.add_le_add a b)
  have q := (card_le_card sub).trans
    (add (add (add (add g (z 6 (by decide) (by decide))) (z 8 (by decide) (by decide)))
      (z 12 (by decide) (by decide))) (z 24 (by decide) (by decide)))
  exact (by decide : ¬(range 24).card ≤ 12+24/6+24/8+24/12+24/24) q

def fourSix : Collection := {leftSix,six,shift six 6 3,shift six 12 3}

theorem six_upper {A : Mask} (h : IsIrreducibleCoveringSet A) (c : A.card = 6) :
    A ∈ fourSix := by
  have b : ∀ a ∈ A, a ≤ 35 := fun a m =>
    (test h (k:=6) c.le (divides_period m)).trans (by decide)
  have s : A ⊆ small := (five_jump h b).resolve_right (by omega)
  have card : (small \ A).card = 1 := by
    rw [card_sdiff_of_subset s, c]; decide
  obtain ⟨d,e⟩ := card_eq_one.mp card
  have md := mem_sdiff.mp (show d ∈ small \ A by rw [e]; exact mem_singleton_self _)
  have eq : A = small.erase d := by
    refine Subset.antisymm (subset_erase.mpr ⟨s,md.2⟩) ?_
    intro z hz
    obtain ⟨n,m⟩ := mem_erase.mp hz
    by_contra v
    exact n (mem_singleton.mp (e ▸ mem_sdiff.mpr ⟨m,v⟩ : z ∈ ({d} : Mask)))
  subst A
  have split : ∀ a ∈ small, a = 2 ∨ twelve ⊂ small.erase a ∨ small.erase a ∈ fourSix := by
    decide +kernel
  rcases split d md.1 with rfl|u|u
  · exact False.elim (six_no_two h.1)
  · exact False.elim (h.2 twelve u first_critical.1)
  · exact u

theorem six_iff {A : Mask} :
    IsIrreducibleCoveringSet A ∧ A.card = 6 ↔ A ∈ fourSix := by
  refine ⟨fun h => six_upper h.1 h.2, fun m => ?_⟩
  have v : ∀ a ∈ A, 1 < a := (by decide : ∀ B ∈ fourSix, ∀ a ∈ B, 1 < a) _ m
  have c : A.card = 6 := (by decide : ∀ B ∈ fourSix, B.card = 6) _ m
  have win : IsCoveringSet A := by
    have d := m
    simp only [fourSix,mem_insert,mem_singleton] at d
    rcases d with rfl|rfl|rfl|rfl
    · exact okLeft
    · exact ok6
    · exact (shift_match (by decide : 3 ∉ six) (by decide : 3 ∣ 6)).cover ok6 v
    · exact (shift_match (by decide : 3 ∉ six) (by decide : 3 ∣ 12)).cover ok6 v
  refine ⟨certify win ?_, c⟩
  intro B sub i h
  have u : ∀ b ∈ B, b ≤ 35 := fun b n =>
    (test i (k:=5) (by omega) (divides_period n)).trans (by decide)
  rcases gaps i u with rfl|⟨t,_⟩|⟨_,f⟩
  · exact (by decide : ∀ D ∈ fourSix, ¬twelve ⊆ D) _ m sub
  · exact (by decide : ¬24 ≤ 3*2^(5-3)) (test i (k:=5) (by omega) (divides_period t))
  · omega

theorem countSix : irreducibleCount 6 = 4 := by
  have eq : {A : Mask | IsIrreducibleCoveringSet A ∧ A.card = 6} = (fourSix : Set Mask) :=
    Set.ext (fun _ => six_iff)
  unfold irreducibleCount
  rw [eq, Set.ncard_coe_finset]
  decide

theorem common_image :
    shift leftSix 12 4 = shift six 12 3 ∧
    Leads leftSix (shift six 12 3) ∧ Leads six (shift six 12 3) := by
  have e : shift leftSix 12 4 = shift six 12 3 := by decide
  refine ⟨e,?_,shift_match (by decide) (by decide)⟩
  rw [←e]
  exact shift_match (by decide) (by decide)

end Erdos1189.Small
