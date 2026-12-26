import Erdos1189.Transport

/-! Drop the height by one using only divisibility.
Only the largest label can require a replacement. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C S : Mask} {d x : ℕ}

def shift (A : Mask) (x d : ℕ) := insert d (A.erase x)

theorem shift_card (m : x ∈ A) (nd : d ∉ A) : (shift A x d).card = A.card := by
  have n : d ∉ A.erase x := fun md => nd (mem_of_mem_erase md)
  rw [shift,card_insert_of_notMem n,card_erase_of_mem m]
  exact Nat.sub_add_cancel (card_pos.mpr ⟨_,m⟩)

theorem shift_match (nd : d ∉ A) (dv : d ∣ x) : Leads A (shift A x d) := by
  let g (a : ℕ) := if a = x then d else a
  apply Route.leads (f:=g)
  constructor
  · intro a ha b hb eq
    by_cases h : a = x <;> by_cases i : b = x <;>
      simp only [g,h,i,ite_true,ite_false] at eq
    · exact h.trans i.symm
    · exact False.elim (nd (eq.symm ▸ hb))
    · exact False.elim (nd (eq ▸ ha))
    · exact eq
  · intro a ha
    by_cases e : a = x
    · subst a
      rw [show g x = d from ite_eq_left rfl]
      exact ⟨mem_insert_self _ _,dv⟩
    · rw [show g a = a from ite_eq_right e]
      exact ⟨mem_insert_of_mem (mem_erase.mpr ⟨e,ha⟩),dvd_refl _⟩

theorem Leads.lower_one (h : Leads A B) (m : x ∈ A) (n : x ∉ B) :
    ∃ d ∈ B, d ∉ A ∧ d ∣ x ∧ Leads (shift A x d) B := by
  obtain ⟨f,⟨inj,maps⟩,_,fresh⟩ := h.normal
  have nd := fresh x m n
  let d := f x
  let g (a : ℕ) := if a = d then a else f a
  refine ⟨d,(maps _ m).1,nd,(maps _ m).2,Route.leads (f:=g) ?_⟩
  have ge : g d = d := ite_eq_left rfl
  have gh (a : ℕ) (ma : a ∈ A.erase x) : g a = f a :=
    ite_eq_right (by rintro rfl; exact nd (mem_of_mem_erase ma))
  constructor
  · intro a ha b hb eq
    rcases mem_insert.mp ha with rfl|oa <;> rcases mem_insert.mp hb with rfl|ob
    · rfl
    · rw [ge,gh _ ob] at eq
      exact False.elim ((mem_erase.mp ob).1 (inj (mem_of_mem_erase ob) m eq.symm))
    · rw [ge,gh _ oa] at eq
      exact False.elim ((mem_erase.mp oa).1 (inj (mem_of_mem_erase oa) m eq))
    · rw [gh _ oa,gh _ ob] at eq
      exact inj (mem_of_mem_erase oa) (mem_of_mem_erase ob) eq
  · intro a ha
    rcases mem_insert.mp ha with rfl|oa
    · rw [ge]
      exact ⟨(maps _ m).1,dvd_refl _⟩
    · rw [gh _ oa]
      exact maps a (mem_of_mem_erase oa)

def moves (x : ℕ) (A : Mask) : Collection :=
  if x ∈ A then
    ((Ico 2 x).filter (fun d => d ∣ x ∧ d ∉ A)).image (shift A x)
  else {A}

theorem mem_moves {D : Mask} :
    D ∈ moves x A ↔ (x ∉ A ∧ D = A) ∨
      (x ∈ A ∧ ∃ d, 1 < d ∧ d < x ∧ d ∣ x ∧ d ∉ A ∧ shift A x d = D) := by
  by_cases h : x ∈ A
  · simp only [moves,h,ite_true,mem_image,mem_filter,mem_Ico,not_true_eq_false,
      false_and,false_or,true_and]
    exact exists_congr fun _ => ⟨fun ⟨⟨⟨a,b⟩,c,e⟩,z⟩ => ⟨a,b,c,e,z⟩,
      fun ⟨a,b,c,e,z⟩ => ⟨⟨⟨a,b⟩,c,e⟩,z⟩⟩
  · simp [moves,h]
end Erdos1189.Transport
