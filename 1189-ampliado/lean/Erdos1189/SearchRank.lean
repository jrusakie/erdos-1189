import Erdos1189.SearchQuery
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace Erdos1189.Search
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t M : List Index} {H : Finset Index} {P : Collection}

/-! Each grade stores at most the dimension of its ambient space. -/

variable {G : Type} [DecidableEq G] [DecidableEq R]
    (group : Index → G) (f : Index → Raw R)

noncomputable def extent (a : List Index) :=
  spaceOver (RingHom.id R) Unit (a.map f)

omit [DecidableEq R] in
theorem finite (a : List Index) : Module.Finite R (extent f a) := by
  classical
  apply Module.Finite.span_of_finite
  apply Set.Finite.subset (Set.toFinite (↑((a.map f).map (readOver (RingHom.id R) Unit)).toFinset))
  rintro _ ⟨B,m,rfl⟩
  exact List.mem_toFinset.mpr (List.mem_map_of_mem m)

theorem grows (h : ¬ accepts (a.map f) (f e)) :
    Module.finrank R (extent f a) < Module.finrank R (extent f (e::a)) := by
  have := finite f (e::a)
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · apply Submodule.span_mono
    rintro _ ⟨B,m,rfl⟩
    exact ⟨B,List.mem_cons_of_mem _ m,rfl⟩
  intro t
  apply h
  exact (accepts_over (RingHom.id R) Unit).mpr
    (t (Submodule.subset_span ⟨_,List.mem_cons_self,rfl⟩))

noncomputable def dimension (a : List Index) := Module.finrank R (extent f a)

theorem rank (g : G) (a : List Index) :
    (part group g (compact group f a)).length ≤
    dimension f (part group g (compact group f a)) := by
  induction a with
  | nil => simp [compact,part]
  | cons e a ih =>
    simp only [compact]
    by_cases t : accepts ((part group (group e) (compact group f a)).map f) (f e)
    · rw [ite_eq_left t]; exact ih
    · rw [ite_eq_right t]
      by_cases q : group e = g
      · subst g
        rw [show part group (group e) (e::compact group f a) =
          e :: part group (group e) (compact group f a) by simp [part],List.length_cons]
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (grows f t))
      rw [show part group g (e::compact group f a) =
          part group g (compact group f a) by simp [part,q]]
      exact ih

omit [DecidableEq G] [DecidableEq R] in
theorem bounded (Z : Finset (Chain R Unit))
    (h : ∀ b, readOver (RingHom.id R) Unit (f b) ∈ Submodule.span R (↑Z : Set (Chain R Unit))) :
    dimension f a ≤ Z.card := by
  classical
  have v : extent f a ≤ Submodule.span R (↑Z : Set (Chain R Unit)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨B,m,rfl⟩
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    exact h b
  exact (Submodule.finrank_mono v).trans (by simpa using
    (finrank_span_le_card (R:=R) (↑Z : Set (Chain R Unit))))

end Erdos1189.Search
