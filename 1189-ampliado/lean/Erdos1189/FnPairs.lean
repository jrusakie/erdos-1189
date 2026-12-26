import Erdos1189.FaAnswers

/-! Separation on the doubling chains of a list. A separated placement
cannot hit both members of such a pair at the same point. -/
namespace Erdos1189.Fixed
open Finset Grid

def separated (D : Grid.Mask) (a : Grid.Choice) :=
  ∀ d ∈ D, 3 ≤ d → 2*d ∈ D → a (2*d) % d ≠ a d

theorem separated_hits {D : Grid.Mask} {a : Grid.Choice} {z : ℕ} (h : separated D a) :
    ∀ d ∈ D, 3 ≤ d → 2*d ∈ D → z % d = a d → z % (2*d) ≠ a (2*d) := by
  intro d hd large dbl h₁ h₂
  apply h d hd large dbl
  rw [← h₂,Nat.mod_mod_of_dvd _ (dvd_mul_left d 2),h₁]

namespace Fn
variable {D : Mask} {a : Grid.Choice} {d x r : ℕ}

def conflicts (D : Mask) (a : Grid.Choice) :=
  D.filter fun d => 3 ≤ d ∧ 2*d ∈ D ∧ a (2*d) % d = a d

def mark (a : Grid.Choice) (x r u : ℕ) := if u = x then r else a u

theorem mark_regular (ha : Regular D a) (hx : 3 ≤ x) (hr : r < 3) :
    Regular D (mark a x r) := by
  intro u hu
  by_cases e : u = x
  · subst u
    simpa [mark] using hr.trans_le hx
  simpa [mark,e] using ha u hu

theorem fresh (u v : ℕ) : ∃ r : ℕ, r < 3 ∧ r ≠ u ∧ r ≠ v := by
  by_cases h₀ : 0 = u ∨ 0 = v
  · by_cases h₁ : 1 = u ∨ 1 = v
    · exact ⟨2, by omega⟩
    exact ⟨1,by omega⟩
  exact ⟨0,by omega⟩

theorem surviving (hr : r < 3) (lo : r ≠ a (x/2)) (hi : r ≠ a (2*x) % x)
    (h : d ∈ conflicts D (mark a x r)) :
    d ∈ conflicts D a ∧ d ≠ x ∧ 2*d ≠ x := by
  obtain ⟨hd,h3,h₂,eq⟩ := mem_filter.mp h
  have two : 2*d ≠ d := by omega
  have left : d ≠ x := by
    rintro rfl
    exact hi (by simpa [mark,two] using eq.symm)
  have right : 2*d ≠ x := by
    rintro rfl
    have rd : r % d = r := Nat.mod_eq_of_lt (by omega)
    rw [show 2*d/2 = d by omega] at lo
    exact lo (by simpa [mark,two.symm,rd] using eq)
  exact ⟨mem_filter.mpr ⟨hd,h3,h₂,by simpa [mark,left,right] using eq⟩,left,right⟩

theorem mark_smaller (bad : d ∈ conflicts D a) (touch : d = x ∨ 2*d = x)
    (hr : r < 3) (lo : r ≠ a (x/2)) (hi : r ≠ a (2*x) % x) :
    (conflicts D (mark a x r)).card < (conflicts D a).card := by
  apply card_lt_card
  refine ⟨fun _ h => (surviving hr lo hi h).1,fun rev => ?_⟩
  obtain ⟨_,u,v⟩ := surviving hr lo hi (rev bad)
  exact touch.elim u v

end Fn
end Erdos1189.Fixed
