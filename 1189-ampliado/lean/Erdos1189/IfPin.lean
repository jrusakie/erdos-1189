import Erdos1189.IaTask
import Mathlib.Logic.Equiv.Basic

namespace Erdos1189.Rapid
open Finset Incidence

variable {I J Y : Type} [DecidableEq I] [DecidableEq J] [DecidableEq Y]
    {D : J → Finset ℕ} {S : I → Finset J} {U W : Finset J} {A B R : Finset I}
    {F : Finset Y} {T : Y → Finset I} {V : Finset Y}

/-! We can prescribe one ordinary mark on each digit. Use a user
with strictly smallest remaining support when such a user exists.
This choice needs no ordering on the index type after contractions. -/

abbrev anchor (S : I → Finset J) (U : Finset J) (A : Finset I) (i : I) (j : J) :=
  ∀ r ∈ A, j ∈ S r → i = r ∨ (S i ∩ U).card < (S r ∩ U).card

def origin (D : J → Finset ℕ) (j : J) :=
  if v : (D j).Nonempty then (D j).min' v else 0

omit [DecidableEq J] in
theorem origin_mem (d : ∀ j, (D j).Nonempty) (j : J) : origin D j ∈ D j := by
  rw [origin,dite_eq_left (d j)]
  exact min'_mem _ _

omit [DecidableEq I] in
theorem anchor_unique {i r : I} {j : J} (a : i ∈ A) (b : r ∈ A)
    (u : j ∈ S i) (v : j ∈ S r) (s : anchor S U A i j) (t : anchor S U A r j) :
    i = r := by
  rcases s r b v with h|m
  · exact h
  exact ((t i a u).resolve_right (not_lt.mpr m.le)).symm

theorem swapped {x y z : ℕ} {C : Finset ℕ} (a : x ∈ C) (b : y ∈ C) (c : z ∈ C) :
    Equiv.swap x y z ∈ C := by
  rcases eq_or_ne z x with rfl|u
  · simpa only [Equiv.swap_apply_left]
  rcases eq_or_ne z y with rfl|v
  · simpa only [Equiv.swap_apply_right]
  rwa [Equiv.swap_apply_of_ne_of_ne u v]

omit [DecidableEq I] in
theorem normalize (d : ∀ j, (D j).Nonempty) (w : Win D S U B) (A : Finset I) :
    ∃ a, Full D S U B a ∧
      ∀ i ∈ A, i ∈ B → ∀ j ∈ U, j ∈ S i → anchor S U A i j → a i j = origin D j := by
  classical
  obtain ⟨a,g,c⟩ := w
  have pick (j : J) : ∃ t ∈ D j, ∀ i ∈ A, i ∈ B → j ∈ U →
      j ∈ S i → anchor S U A i j → a i j = t := by
    by_cases v : ∃ i ∈ A, i ∈ B ∧ j ∈ U ∧ j ∈ S i ∧ anchor S U A i j
    · obtain ⟨i,m,n,p,r,z⟩ := v
      refine ⟨a i j,g i n j p r,fun l h _ _ e b => ?_⟩
      rw [anchor_unique h m e r b z]
    · refine ⟨_,origin_mem d j,fun i m n p r z => ?_⟩
      exact (v ⟨i,m,n,p,r,z⟩).elim
  choose t h e using pick
  let f (j : J) := Equiv.swap (t j) (origin D j)
  have l (j : J) {z : ℕ} (u : z ∈ D j) : f j z ∈ D j :=
    swapped (h j) (origin_mem d j) u
  refine ⟨fun i j => f j (a i j),⟨fun i m j p r => l j (g i m j p r),?_⟩,?_⟩
  · intro x b
    obtain ⟨i,m,z⟩ := c (fun j => f j (x j)) (fun j p => l j (b j p))
    refine ⟨i,m,fun j p r => ?_⟩
    have y : f j (x j) = a i j := z j p r
    change x j = f j (a i j)
    rw [←y]
    exact (Equiv.swap_apply_self _ _ _).symm
  · intro i m n j p r z
    dsimp only [f]
    rw [e j i m n p r z,Equiv.swap_apply_left]

end Erdos1189.Rapid
