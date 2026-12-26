import Erdos1189.StepSlots
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! An elementary version of the local lemma for one forbidden word per row.
The counting argument is on a finite product; no probability axioms. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}
variable [Fintype J] {a : I → J → ℕ} {i : I} {x : J → ℕ}

def matchingRow (S : I → Finset J) (a : I → J → ℕ) (i : I) (x : J → ℕ) :=
  ∀ j ∈ S i, x j = a i j

def safe (D : J → Finset ℕ) (S : I → Finset J) (A : Finset I)
    (a : I → J → ℕ) (T : Finset J) :=
  (Fintype.piFinset D).filter fun x => ∀ i ∈ A, S i ⊆ T → ¬matchingRow S a i x

theorem mem_safe : x ∈ safe D S A a T ↔
    (∀ j, x j ∈ D j) ∧ (∀ i ∈ A, S i ⊆ T → ¬matchingRow S a i x) := by
  simp only [safe,mem_filter,Fintype.mem_piFinset]

def loss (D : J → Finset ℕ) (S : I → Finset J) (A : Finset I)
    (a : I → J → ℕ) (T : Finset J) (j : J) (i : I) :=
  (safe D S A a (T.erase j)).filter (matchingRow S a i)

def slackWords (D : J → Finset ℕ) (U : Finset J) :=
  Fintype.piFinset (fun j => if j ∈ U then D j else {0})

theorem slack_card : (slackWords D U).card = ∏ j ∈ U, (D j).card := by
  rw [slackWords,Fintype.card_piFinset]
  simp [apply_ite Finset.card]

theorem loss_factor (D : J → Finset ℕ) (S : I → Finset J) (A : Finset I)
    (a : I → J → ℕ) (T : Finset J) (m : j ∈ S i) :
    (loss D S A a T j i).card * (∏ t ∈ S i, (D t).card) ≤
      (safe D S A a (T \ S i)).card := by
  let f (z : (J → ℕ) × (J → ℕ)) (t : J) := if t ∈ S i then z.2 t else z.1 t
  rw [←slack_card,←card_product]
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨b,e⟩ := mem_product.mp h
    obtain ⟨v,p⟩ := mem_safe.mp (mem_filter.mp b).1
    have d := Fintype.mem_piFinset.mp e
    refine mem_safe.mpr ⟨fun t => ?_,fun r u c k => ?_⟩
    · by_cases s : t ∈ S i
      · simpa only [f,ite_eq_left s] using d t
      · simpa only [f,ite_eq_right s] using v t
    · apply p _ u (fun t l => mem_erase.mpr
        ⟨fun g => (mem_sdiff.mp (c l)).2 (g.symm ▸ m),(mem_sdiff.mp (c l)).1⟩)
      intro t l
      simpa only [f,ite_eq_right (mem_sdiff.mp (c l)).2] using k _ l
  · rintro ⟨x,y⟩ h ⟨u,v⟩ g e
    obtain ⟨bx,by'⟩ := mem_product.mp h
    obtain ⟨bu,bv⟩ := mem_product.mp g
    apply Prod.ext
    · funext t
      by_cases r : t ∈ S i
      · exact ((mem_filter.mp bx).2 t r).trans ((mem_filter.mp bu).2 t r).symm
      · simpa only [f,ite_eq_right r] using congrFun e t
    · funext t
      by_cases r : t ∈ S i
      · simpa only [f,ite_eq_left r] using congrFun e t
      · have ey : y t = 0 := by
          simpa only [ite_eq_right r,mem_singleton] using Fintype.mem_piFinset.mp by' t
        have ev : v t = 0 := by
          simpa only [ite_eq_right r,mem_singleton] using Fintype.mem_piFinset.mp bv t
        exact ey.trans ev.symm

def risks (S : I → Finset J) (A : Finset I) (T : Finset J) (j : J) :=
  (uses S A j).filter fun i => S i ⊆ T

theorem loss_union (D : J → Finset ℕ) (S : I → Finset J) (A : Finset I)
    (a : I → J → ℕ) (T : Finset J) (j : J) :
    (safe D S A a (T.erase j)).card ≤ (safe D S A a T).card +
       ∑ i ∈ risks S A T j, (loss D S A a T j i).card := by
  have b : safe D S A a (T.erase j) ⊆
      (safe D S A a T) ∪ ((risks S A T j).biUnion (loss D S A a T j)) := by
    intro x h
    obtain ⟨v,g⟩ := mem_safe.mp h
    by_cases t : ∀ i ∈ A, S i ⊆ T → ¬matchingRow S a i x
    · exact mem_union_left _ (mem_safe.mpr ⟨v,t⟩)
    push Not at t
    obtain ⟨i,m,e,r⟩ := t
    have y : j ∈ S i := by
      by_contra n
      exact g i m (fun u l => mem_erase.mpr ⟨fun p => n (p ▸ l),e l⟩) r
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨m,y⟩,e⟩,mem_filter.mpr ⟨h,r⟩⟩)
  exact (card_le_card b).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

end
end Erdos1189.Incidence
