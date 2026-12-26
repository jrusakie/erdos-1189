import Erdos1189.Wide
import Mathlib.Data.Nat.Choose.Bounds

/-! A failed Hall inequality describes a full interval of the inclusion
lattice. Its top is obtained by keeping just enough permitted slots.
The number of tops depends on the size of the short certificate alone. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D U S T : Mask} {k x : ℕ} {P F : Collection}

def clip (D T : Mask) : Collection :=
  let J := lower T D
  (powersetCard (min (T.card-1) J.card) J).image (fun E => (D \ J) ∪ E)

def fracture (C D : Mask) := (C.powerset.erase ∅).biUnion (clip D)

theorem clip_mem (m : A ∈ clip D T) (n : T ≠ ∅) :
    A ⊆ D ∧ (lower T A).card < T.card := by
  obtain ⟨E,e,rfl⟩ := mem_image.mp m
  obtain ⟨s,c⟩ := mem_powersetCard.mp e
  have js : lower T D ⊆ D := filter_subset _ _
  have sub : (D \ lower T D) ∪ E ⊆ D := union_subset sdiff_subset (s.trans js)
  refine ⟨sub,lt_of_le_of_lt (card_le_card (t:=E) ?_) ?_⟩
  · intro d md
    obtain ⟨q,h⟩ := mem_lower.mp md
    exact (mem_union.mp q).resolve_left fun v =>
      (mem_sdiff.mp v).2 (mem_lower.mpr ⟨sub q,h⟩)
  · have := card_pos.mpr (nonempty_iff_ne_empty.mpr n)
    omega

theorem clip_large (s : A ⊆ D) (l : (lower T A).card < T.card) :
    ∃ B ∈ clip D T, A ⊆ B := by
  have b : lower T A ⊆ lower T D := by
    intro d m
    obtain ⟨a,h⟩ := mem_lower.mp m
    exact mem_lower.mpr ⟨s a,h⟩
  obtain ⟨E,i,j,q⟩ := exists_subsuperset_card_eq b
    (le_min (Nat.le_sub_one_of_lt l) (card_le_card b)) (min_le_right _ _)
  refine ⟨_,mem_image.mpr ⟨E,mem_powersetCard.mpr ⟨j,q⟩,rfl⟩,?_⟩
  intro d h
  by_cases m : d ∈ lower T D
  · exact mem_union_right _ (i (mem_lower.mpr ⟨h,(mem_lower.mp m).2⟩))
  exact mem_union_left _ (mem_sdiff.mpr ⟨s h,m⟩)

theorem fracture_mem (m : A ∈ fracture C D) : A ⊆ D ∧ ¬Leads C A := by
  obtain ⟨T,t,u⟩ := mem_biUnion.mp m
  obtain ⟨n,h⟩ := mem_erase.mp t
  obtain ⟨s,l⟩ := clip_mem u n
  exact ⟨s,fun v => l.not_ge (v T h)⟩

theorem fracture_large (s : A ⊆ D) (n : ¬Leads C A) :
    ∃ B ∈ fracture C D, A ⊆ B := by
  unfold Leads at n
  push Not at n
  obtain ⟨T,t,l⟩ := n
  obtain ⟨B,m,i⟩ := clip_large s l
  have ng : T ≠ ∅ := by rintro rfl; simp at l
  exact ⟨B,mem_biUnion.mpr ⟨T,mem_erase.mpr ⟨ng,t⟩,m⟩,i⟩

theorem clip_bound (v : ∀ i ∈ D, 1 < i) (h : IsIrreducibleCoveringSet C)
    (t : T ⊆ C) : (clip D T).card ≤ 2^((C.card-1)*(C.card-1)) := by
  let J := lower T D
  have js : J ⊆ Icc 2 (2^(C.card-1)) := by
    intro i m
    obtain ⟨d,a,u,z⟩ := mem_lower.mp m
    exact mem_Icc.mpr ⟨v _ d,(Nat.le_of_dvd (zero_lt_one.trans (h.1.1 _ (t u))) z).trans
      (modulus_bound h _ (t u))⟩
  have j := card_le_card js
  rw [Nat.card_Icc] at j
  have pos : 0 < 2^(C.card-1) := pow_pos (by decide) _
  let b := min (T.card-1) J.card
  have le : J.card + 1 - b ≤ 2^(C.card-1) := by omega
  have e : b ≤ C.card-1 := (min_le_left _ _).trans (Nat.sub_le_sub_right (card_le_card t) _)
  refine card_image_le.trans ?_
  rw [card_powersetCard,pow_mul]
  exact (Nat.choose_le_sub_pow J.card b).trans ((Nat.pow_le_pow_left le _).trans
    (Nat.pow_le_pow_right pos e))

def weight (C : Mask) := C.card + (C.card-1)*(C.card-1)

theorem fracture_bound (v : ∀ i ∈ D, 1 < i) (h : IsIrreducibleCoveringSet C) :
    (fracture C D).card ≤ 2^weight C := by
  unfold weight
  rw [pow_add]
  apply (card_biUnion_le_card_mul _ _ (2^((C.card-1)*(C.card-1))) ?_).trans
  · apply Nat.mul_le_mul_right
    exact (card_le_card (erase_subset _ _)).trans (card_powerset C).le
  · intro T m
    exact clip_bound v h (mem_powerset.mp (mem_erase.mp m).2)

end Erdos1189.Transport
