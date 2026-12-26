import Erdos1189.GapJoint
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace Erdos1189.RankGap
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open scoped Classical
variable {F G : List Col} {E : List Mask} {f : Mask → Col} {Q : Mask → Prop}

/-! Compute the increment of rank by rational elimination. The
dimension is the same over any characteristic-zero field. -/

variable [CharZero K]

def gain (F : List Col) : List Col → ℕ
  | [] => 0
  | C::G => (if accepts (G ++ F) C then 0 else 1) + gain F G

omit [CharZero K] in
theorem finite (K Z : Type) [Field K] (F : List Col) : Module.Finite K (space K Z F) := by
  apply Module.Finite.span_of_finite
  apply Set.Finite.subset (Set.toFinite (↑((F.map (parse K Z)).toFinset)))
  rintro _ ⟨C,m,rfl⟩
  exact List.mem_toFinset.mpr (List.mem_map_of_mem m)

omit [CharZero K] in
theorem one_more (K Z : Type) [Field K] (F : List Col) (C : Col) :
    space K Z (C::F) = space K Z F ⊔ Submodule.span K {parse K Z C} := by
  have t : {x | ∃ P ∈ C::F, parse K Z P = x} =
      insert (parse K Z C) {x | ∃ P ∈ F, parse K Z P = x} := by
    ext x
    simp [or_and_right,exists_or,eq_comm]
  rw [space,t,Submodule.span_insert,sup_comm,space]

theorem rank_step (Z : Type) (F : List Col) (C : Col) :
    Module.finrank K (space K Z (C::F)) =
    (if accepts F C then 0 else 1) + Module.finrank K (space K Z F) := by
  have := finite K Z F
  rw [one_more]
  split
  next v =>
    rw [accepts_iff K Z] at v
    rw [sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v)),zero_add]
  next v =>
    rw [accepts_iff K Z] at v
    have n : parse K Z C ≠ 0 := fun h => v (h.symm ▸ (space K Z F).zero_mem)
    have d := (Submodule.disjoint_span_singleton' n).mpr v
    have e := Submodule.finrank_sup_add_finrank_inf_eq
      (space K Z F) (Submodule.span K {parse K Z C})
    rw [d.eq_bot,finrank_span_singleton n] at e
    simpa [add_comm] using e

theorem dimension (K Z : Type) [Field K] [CharZero K] (F G : List Col) :
    Module.finrank K (space K Z (G ++ F)) = gain F G + Module.finrank K (space K Z F) := by
  induction G with
  | nil => simp [gain]
  | cons C G ih =>
    rw [List.cons_append,rank_step Z,ih,gain,add_assoc]

end Erdos1189.RankGap
