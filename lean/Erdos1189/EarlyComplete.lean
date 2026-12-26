import Erdos1189.EarlyBound
/-! Guaranteed completion of the degree-adaptive reconstruction. -/
namespace Erdos1189.Spectral
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Fibre Erdos1189.Grid
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r d p h : ℕ} {u : List ℕ}
    {U : Finset ℕ} {b c : Index} {ξ : K} {y z : ℕ → ℤ} {E : Index → Index → Prop}

theorem match_links (L : ℕ) (U : Mask) : equalWeight L U (Link L U) :=
  fun _ _ h => ⟨h.1.1,h.2.1.1,h.2.2⟩

theorem complete_moves (a : u.toFinset.card = k) (p : 0 < L) (η : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ u.toFinset, i ∣ L) (d : u.Nodup) (g : First (Phase.marks L ξ) k u.toFinset) :
    ∃ M : Direction (Link L u.toFinset) → Slice K L k u → Slice K L k u, usable (r:=k+1) M := by
  have f (t : Direction (Link L u.toFinset)) (x : Slice K L k u) :
      ∃ y : Slice K L k u, action L k u t.val.1 t.val.2 x y := by
    obtain ⟨w,m,b⟩ := shift_surjective v p η g d a t.property.2.1.1
      (projectedValues k (k+1) u v p η x)
    refine ⟨⟨_,shift_fixed t.property.1 m⟩,w,m,
      (same_values v p η g d x (shift_fixed t.property.2.1 m)).mpr fun q => ?_,?_⟩
    · rw [b,on_class]
    · dsimp only
      rw [sub_self]
      exact zero_mem _
  choose M h using f
  refine ⟨M,fun t x => ?_⟩
  obtain ⟨w,⟨z,l,r⟩,b,c⟩ := h t x
  exact ⟨w,⟨z,l,fun i m => (r i m).mono (by omega)⟩,b,c⟩

theorem first_placement (a : U.card = k) (w : IsCoveringSet U) :
    Nonempty (Placement (period U) k U) := by
  obtain ⟨f,t,b⟩ := (Grid.period_iff w.1 Subset.rfl).mpr w
  refine ⟨⟨(U,fun i => if i ∈ U then f i else 0),Subset.rfl,a,?_,?_,?_⟩⟩
  · intro i m
    exact (ite_eq_left m).trans_lt (t _ m)
  · intro i m
    exact ite_eq_right m
  intro z m
  obtain ⟨i,s,e⟩ := b z m
  exact ⟨i,s,e.trans (ite_eq_left s).symm⟩

theorem guarantee (a : u.toFinset.card = k) (d : u.Nodup)
    (w : IsIrreducibleCoveringSet u.toFinset) (η : IsPrimitiveRoot ξ (period u.toFinset)) :
    let U := u.toFinset
    let L := period U
    let E := Link L U
    detects U L E ∧
      (∃ M : Direction E → Slice K L k u → Slice K L k u, usable (r:=k+1) M) ∧
      ∀ (M : Direction E → Slice K L k u → Slice K L k u) (m : usable (r:=k+1) M),
        Function.Bijective (identify a (Nat.pos_of_ne_zero (period_ne w.1.1)) η
          (fun _ s => divides_period s) d (match_links L U) m) := by
  intro U L E
  have v : ∀ i ∈ U, i ∣ L := fun i m => divides_period m
  have p := Nat.pos_of_ne_zero (period_ne w.1.1)
  have g : First (Phase.marks L ξ) k U := by
    apply (first_iff w.1.1 η).mpr
    intro S s y
    have z := Subset.antisymm s (Classical.byContradiction fun n => w.2 _ ⟨s,n⟩ y)
    rw [z,a]
  obtain ⟨q⟩ := first_placement a w.1
  have f := enough_links w.1.1 (fun _ s => internal p η v g a q s)
  exact ⟨f,complete_moves a p η v d g,fun M m =>
    full_grade a p η v d (match_links L U) f m g (Nat.le_succ k)⟩

end
end Erdos1189.Spectral
