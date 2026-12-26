import Erdos1189.DenseStock
import Mathlib.Data.Finset.Sort

namespace Erdos1189.Dense
open Finset
open scoped Classical
noncomputable section

variable {S T : Scope} {a b k : ℕ}

def first (S : Scope) (k : ℕ) : Scope :=
  (range k).image fun i => if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0

theorem first_iff (hk : k ≤ S.card) :
    a ∈ first S k ↔ ∃ i : Fin S.card, i.val < k ∧ S.orderEmbOfFin rfl i = a := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    have le := mem_range.mp hi
    have lt := le.trans_le hk
    exact ⟨⟨i,lt⟩,le,by simpa [lt] using e⟩
  · rintro ⟨i,hi,e⟩
    exact mem_image.mpr ⟨i,mem_range.mpr hi, by simpa [i.isLt] using e⟩

theorem first_card (hk : k ≤ S.card) : (first S k).card = k := by
  rw [first,card_image_of_injOn,card_range]
  intro i hi j hj e
  have ei := (mem_range.mp hi).trans_le hk
  have ej := (mem_range.mp hj).trans_le hk
  simp only [dite_eq_left ei,dite_eq_left ej] at e
  exact congrArg Fin.val ((S.orderEmbOfFin rfl).injective e)

theorem first_subset (hk : k ≤ S.card) : first S k ⊆ S := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := (first_iff hk).mp hp
  exact S.orderEmbOfFin_mem rfl i

theorem first_mono (e : a ≤ b) (S : Scope) : first S a ⊆ first S b :=
  image_subset_image (range_mono e)

theorem first_bound (h : T ⊆ S) (ht : ∀ t ∈ T, t ≤ b) (hk : k ≤ T.card) :
    ∀ a ∈ first S k, a ≤ b := by
  have hks := hk.trans (card_le_card h)
  intro a ha
  obtain ⟨i,hi,ef⟩ := (first_iff hks).mp ha
  by_contra! lg
  have sub : T ⊆ first S i := by
    intro t he
    obtain ⟨j,hj⟩ := (S.orderIsoOfFin rfl).surjective ⟨t,h he⟩
    have eq : S.orderEmbOfFin rfl j = t := congrArg Subtype.val hj
    have lt : j < i := by
      apply (S.orderEmbOfFin rfl).lt_iff_lt.mp
      rw [ef,eq]
      exact lt_of_le_of_lt (ht _ he) lg
    exact (first_iff i.isLt.le).mpr ⟨j,lt,eq⟩
  have := card_le_card sub
  rw [first_card i.isLt.le] at this
  omega

end
end Erdos1189.Dense
