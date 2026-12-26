import Erdos1189.DeficitSeats
import Mathlib.Order.Lattice.Nat
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R H : Finset I} {j : J} {s : ℕ}
    {P Q : Finset (Option I)}

/-! Deficit is an independent statistic on the other rows. It is
a minimum over markings of the other rows, and is attained. -/

def possibilities (D : J → Finset ℕ) (S : I → Finset J) (U W : Finset J) (A : Finset I) :=
  {n : ℕ | ∃ a, legalMarks D S U A a ∧ (blanks D S U W A a).card = n}

def deficit (D : J → Finset ℕ) (S : I → Finset J) (U W : Finset J) (A : Finset I) :=
  sInf (possibilities D S U W A)

theorem realizes_min (v : ∀ i, (D i).Nonempty) (S : I → Finset J) (U W : Finset J)
    (A : Finset I) :
    ∃ a, legalMarks D S U A a ∧ (blanks D S U W A a).card = deficit D S U W A := by
  choose z m using v
  exact Nat.sInf_mem (show (possibilities D S U W A).Nonempty from
    ⟨_,fun _ => z,fun _ _ j _ _ => m j,rfl⟩)

theorem bounds_min {a : I → J → ℕ} (h : legalMarks D S U A a) (W : Finset J) :
    deficit D S U W A ≤ (blanks D S U W A a).card :=
  Nat.sInf_le (show _ ∈ possibilities D S U W A from ⟨a,h,rfl⟩)

theorem fewer (v : ∀ i, (D i).Nonempty) (b : B ⊆ A) (w : W ⊆ U) :
    deficit D S U W A ≤ deficit D S U W B := by
  obtain ⟨a,g,r⟩ := realizes_min v S U W B
  choose z t using v
  let c i := if i ∈ B then a i else z
  have h : legalMarks D S U A c := by
    intro i _ j q m
    by_cases e : i ∈ B
    · simpa [c,e] using g i e j q m
    simpa [c,e] using t j
  rw [←r]
  apply (bounds_min h W).trans
  apply card_le_card
  intro y m
  obtain ⟨x,l,f,rfl⟩ := (missed_iff w).mp m
  refine (missed_iff w).mpr ⟨x,l,?_,rfl⟩
  intro i e
  simpa only [c,ite_eq_left e] using f i (b e)

theorem with_copies (v : ∀ i, (D i).Nonempty) (w : W ⊆ U)
    (l : Disjoint A R) (p : ∀ i ∈ R, S i ∩ U = W) :
    Win D S U (A ∪ R) ↔ deficit D S U W A ≤ R.card := by
  constructor
  · rintro ⟨a,f⟩
    have g : legalMarks D S U A a := fun i m => f.1 i (mem_union_left _ m)
    exact (bounds_min g W).trans (seats_needed w p f)
  intro h
  obtain ⟨a,q,t⟩ := realizes_min v S U W A
  exact enough_slots v w l p q (t.le.trans h)

end
end Erdos1189.Incidence
