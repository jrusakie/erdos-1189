import Erdos1189.Zones
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-! A deterministic alternative. Some congruence cut has many local
rows on both sides, or a single orientation of the cuts controls all
but a bounded number of marks. No knowledge of a covering is an input. -/
namespace Erdos1189.Grid
open Finset
def dir (D : Finset Cut) (j : Cut) : Bool := decide (j ∈ D)
def charge (J D : Finset Cut) : Price := fun d a =>
  if ∃ j ∈ J, j.1 ∣ d ∧ decide (a % j.1 = j.2) = dir D j then 1 else 0

theorem bill_eq (J D : Finset Cut) (S : Mask) (a : Choice) :
    bill (charge J D) S a = (J.biUnion fun j => side j a S (dir D j)).card := by
  let f := fun d => ∃ j ∈ J, j.1 ∣ d ∧ decide (a d % j.1 = j.2) = dir D j
  have he : J.biUnion (fun j => side j a S (dir D j)) = S.filter f := by
    ext d
    simp only [mem_biUnion,side,mem_filter,f]
    constructor
    · rintro ⟨j,hj,h,ht⟩
      exact ⟨h,j,hj,ht⟩
    · rintro ⟨h,j,hj,ht⟩
      exact ⟨j,hj,h,ht⟩
  rw [he]
  change (∑ d ∈ S, if f d then (1:ℕ) else 0) = _
  simp only [sum_boole, Nat.cast_id]

theorem orient {J : Finset Cut} {S : Mask} {a : Choice} {T : ℕ}
    (h : ¬ ∃ j ∈ J, ∀ v, T ≤ (side j a S v).card) :
    ∃ D ∈ J.powerset, bill (charge J D) S a ≤ J.card * (T-1) := by
  let D := J.filter fun j => (side j a S true).card < T
  have small (j) (hj : j ∈ J) : (side j a S (dir D j)).card ≤ T-1 := by
    by_cases ht : (side j a S true).card < T
    · have he : dir D j = true := by simp [dir,D,hj,ht]
      rw [he]
      omega
    · have he : dir D j = false := by simp [dir,D,hj,ht]
      rw [he]
      have hf : ¬ T ≤ (side j a S false).card :=
        fun g => h ⟨j,hj,by rintro (_|_) <;> first | exact g | exact le_of_not_gt ht⟩
      omega
  refine ⟨D,mem_powerset.mpr (filter_subset _ _),?_⟩
  rw [bill_eq]
  exact card_biUnion_le.trans ((sum_le_sum small).trans (by simp))

theorem part_count (S : Mask) (j : Cut) (a : Choice) :
    (outside S j).card + ((side j a S true).card + (side j a S false).card) = S.card := by
  have ds : Disjoint (side j a S true) (side j a S false) := by
    refine disjoint_left.mpr fun d h g => ?_
    have := (mem_filter.mp h).2.2.symm.trans (mem_filter.mp g).2.2
    contradiction
  have do' : Disjoint (outside S j) (side j a S true ∪ side j a S false) := by
    refine disjoint_left.mpr fun d h g => ?_
    rcases mem_union.mp g with k | k <;> exact (mem_filter.mp h).2 (mem_filter.mp k).2.1
  rw [← card_union_of_disjoint ds,← card_union_of_disjoint do']
  congr 1
  ext d
  simp [outside,side]
  tauto

def concentrated (W U : Mask) (k T : ℕ) (J : Finset Cut) : Collection :=
  J.powerset.biUnion fun D =>
    finish W (table W U full (charge J D) k (J.card*(T-1)))

def dispersed (W U : Mask) (k T : ℕ) (J : Finset Cut) : Collection :=
  (J.biUnion (divided W U (k-T))).filter fun S => S.card ≤ k

def portfolio (W U : Mask) (k T : ℕ) (J : Finset Cut) :=
  concentrated W U k T J ∪ dispersed W U k T J

theorem dichotomy {W U S : Mask} {k T : ℕ} {J : Finset Cut} :
    S ∈ portfolio W U k T J ↔ S ⊆ U ∧ S.card ≤ k ∧ Possible W S := by
  rw [portfolio,mem_union]
  constructor
  · rintro (hc | hd)
    · obtain ⟨D,_,h⟩ := mem_biUnion.mp hc
      obtain ⟨sub,cap,a,reg,sol,_⟩ := mem_finish.mp h
      exact ⟨sub,cap,a,reg,sol⟩
    · obtain ⟨u,cap⟩ := mem_filter.mp hd
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp u
      obtain ⟨sub,ps⟩ := divided_sound hj
      exact ⟨sub,cap,ps⟩
  · rintro ⟨sub,cap,a,reg,sol⟩
    by_cases h : ∃ j ∈ J, ∀ v, T ≤ (side j a S v).card
    · right
      obtain ⟨j,hj,g⟩ := h
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,divided_complete sub reg sol j ?_⟩, cap⟩
      have := part_count S j a
      have ht := g true
      have hf := g false
      rintro (_|_) <;> omega
    · left
      obtain ⟨D,hD,small⟩ := orient h
      exact mem_biUnion.mpr ⟨D,hD,mem_finish.mpr ⟨sub,cap,a,reg,sol,small⟩⟩

def minimal (R : Collection) : Collection :=
  R.filter fun S => ∀ A ∈ R, ¬ A ⊂ S

theorem mem_minimal {R : Collection} {S : Mask} :
    S ∈ minimal R ↔ S ∈ R ∧ ∀ A ∈ R, ¬ A ⊂ S := mem_filter

theorem frontier {W U S : Mask} {k T : ℕ} {J : Finset Cut} :
    S ∈ minimal (portfolio W U k T J) ↔
      S ⊆ U ∧ S.card ≤ k ∧ Possible W S ∧ ∀ A : Mask, A ⊂ S → ¬ Possible W A := by
  rw [mem_minimal,dichotomy]
  constructor
  · rintro ⟨⟨sub,c,p⟩,mn⟩
    refine ⟨sub,c,p,fun A h q => ?_⟩
    exact mn A (dichotomy.mpr ⟨h.1.trans sub,(card_le_card h.1).trans c,q⟩) h
  · rintro ⟨sub,c,p,mn⟩
    exact ⟨⟨sub,c,p⟩,fun A h t => mn A t (dichotomy.mp h).2.2⟩

end Erdos1189.Grid
