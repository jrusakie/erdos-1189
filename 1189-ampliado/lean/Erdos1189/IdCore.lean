import Erdos1189.IfPin
import Mathlib.Data.Finset.Pi

namespace Erdos1189.Rapid
open Finset Incidence

variable {I J Y : Type} [DecidableEq I] [DecidableEq J] [DecidableEq Y]
    {D : J → Finset ℕ} {S : I → Finset J} {U W : Finset J} {A B R : Finset I}
    {F : Finset Y} {T : Y → Finset I} {V : Finset Y}

/-! Fix one class of equal supports R. A word only assigns
the ordinary incidences. In particular it has no field at any
of the copies or at an unused coordinate. -/

def repeated (S : I → Finset J) (U W : Finset J) (A : Finset I) :=
  A.filter fun i => S i ∩ U = W

def sites (S : I → Finset J) (U : Finset J) (A : Finset I) :=
  (A ×ˢ U).filter fun z => z.2 ∈ S z.1

omit [DecidableEq I] in
theorem mem_sites {i : I} {j : J} :
    (i,j) ∈ sites S U A ↔ i ∈ A ∧ j ∈ U ∧ j ∈ S i := by
  simp [sites,and_assoc]

def palette (D : J → Finset ℕ) (S : I → Finset J) (U : Finset J)
    (A : Finset I) (r : I × J) : Finset ℕ :=
  if anchor S U A r.1 r.2 then {origin D r.2} else D r.2

def texts (D : J → Finset ℕ) (S : I → Finset J) (U : Finset J) (A : Finset I) :=
  (sites S U A).pi (β:=fun _ => ℕ) (palette D S U A)

def marks {H : Finset (I × J)} (t : ∀ z ∈ H, ℕ) (i : I) (j : J) :=
  if h : (i,j) ∈ H then t (i,j) h else 0

theorem legal (d : ∀ j, (D j).Nonempty) {t : ∀ z ∈ sites S U A, ℕ} (a : t ∈ texts D S U A) :
    legalMarks D S U A (marks t) := by
  intro i m j n v
  have g : (i,j) ∈ sites S U A := mem_sites.mpr ⟨m,n,v⟩
  rw [marks,dite_eq_left g]
  have p := mem_pi.mp a _ g
  simp only [palette] at p
  split at p
  · rw [mem_singleton.mp p]
    exact origin_mem d j
  exact p

theorem extend (d : ∀ j, (D j).Nonempty) (s : B ⊆ A)
    {a : I → J → ℕ} (g : legalMarks D S U B a)
    (z : ∀ i ∈ A, i ∈ B → ∀ j ∈ U, j ∈ S i → anchor S U A i j → a i j = origin D j) :
    ∃ t ∈ texts D S U A, ∀ i ∈ B, ∀ j ∈ U, j ∈ S i → marks t i j = a i j := by
  let t (r : I × J) (_ : r ∈ sites S U A) :=
    if r.1 ∈ B then a r.1 r.2 else origin D r.2
  refine ⟨t,mem_pi.mpr ?_,?_⟩
  · rintro ⟨i,j⟩ e
    obtain ⟨m,u,f⟩ := mem_sites.mp e
    dsimp only [t,palette]
    by_cases q : i ∈ B
    · rw [ite_eq_left q]
      split
      · exact mem_singleton.mpr (z i m q j u f (by assumption))
      · exact g i q j u f
    rw [ite_eq_right q]
    split
    · exact mem_singleton_self _
    · exact origin_mem d j
  · intro i m j n p
    have e : (i,j) ∈ sites S U A := mem_sites.mpr ⟨s m,n,p⟩
    simp only [marks,dite_eq_left e,t,ite_eq_left m]

omit [DecidableEq I] [DecidableEq J] in
theorem same_missing {a b : I → J → ℕ} (s : W ⊆ U)
    (e : ∀ i ∈ A, ∀ j ∈ U, j ∈ S i → a i j = b i j) :
    blanks D S U W A a = blanks D S U W A b := by
  ext y
  rw [missed_iff s, missed_iff s]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  unfold misses Reads
  refine forall_congr' fun i => forall_congr' fun h => not_congr ?_
  exact forall_congr' fun j => forall_congr' fun p => forall_congr'
    fun r => by rw [e i h j p r]

end Erdos1189.Rapid
