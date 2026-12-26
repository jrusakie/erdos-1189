import Erdos1189.TapeFactor
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}
open Erdos1189.Register

/-! Exact local certification of the least feasible ceiling. -/

variable {R : QuotientTable k} {w q : Quote k}

theorem realization (d : u.Nodup) (l : u.toFinset = stock k x) (m : x ∈ u)
    (t : A ⊆ u.toFinset) (f : A.card = k) (p : equations u r (rule k x A) w q R)
    (g : visible u r (rule k x A) R A) :
    inspect u r x A (plainTable u r w) (plainTable u r q) (longTable u r R) := by
  have v : ∀ i ∈ u, 1 < i := fun i z => proper k x i (l ▸ List.mem_toFinset.mpr z)
  rw [inspect_iff _ _ _ _ _ _ _ d l]
  refine ⟨t,f,m,⟨?_,?_⟩,?_⟩
  · intro e s c a z j
    rw [contribution_table d s a j,contribution_table d s a (at_zero u d v)]
    exact p.1 e s c a z j
  · intro e s
    rw [due_table d s,response_table d s v,plain_value d q s]
    exact p.2 e s
  obtain ⟨e,s,b,n⟩ := g
  exact ⟨e,s,b,by rw [response_table d s v]; exact n⟩

theorem factorized (h : 1 ≤ k) (d : u.Nodup) (l : u.toFinset = stock k x)
    (y : result k x A) :
    ∃ W Q : Plain k, ∃ R : Decorated k, inspect u (k+1) x A W Q R := by
  obtain ⟨t,f,w,q,R,a,n⟩ := necessary h l d y
  have j := List.mem_toFinset.mp (t y.2.1.1)
  exact ⟨_,_,_,realization d l j t f a n⟩

def evidence (u : List ℕ) (k x : ℕ) (A : Mask) :=
  ∃ r ≤ k+1, ∃ W Q : Plain k, ∃ R : Decorated k, inspect u r x A W Q R

theorem optimizer (h : 1 ≤ k) (d : u.Nodup) (l : u.toFinset = stock k x) :
    evidence u k x A ↔ result k x A := by
  constructor
  · rintro ⟨r,_,W,Q,R,g⟩
    exact accept u r x A W Q R h d l g
  exact fun y => ⟨_,le_rfl,factorized h d l y⟩

theorem exact_threshold (h : 1 ≤ k) (d : u.Nodup) (l : u.toFinset = stock k x) :
    IsLeast (largestModulus k) x ↔ ∃ A, evidence u k x A := by
  simp only [by_support,optimizer h d l]

theorem returns (h : 5 ≤ k) (d : u.Nodup) (l : u.toFinset = stock k x) :
    (∃ A, evidence u k x A) ↔ x = (erdos_1189.parts.ii.answer k).1 := by
  rw [←exact_threshold (by omega) d l]
  have z := (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1
  exact ⟨fun y => y.unique z,fun f => f.symm ▸ z⟩

end
end Erdos1189.Tape
