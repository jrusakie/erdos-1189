import Erdos1189.SweepOrder
/-! All prefix exclusions are simultaneous. Only the emitted labels need
positive checks for early termination. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

variable [DecidableEq R] {F : List (Raw R)} {B : Raw R} {φ : R →+* K}
variable {s : State R}

def complete (U : Mask) (k r : ℕ) (H : Finset Index) :=
  ∀ A ⊆ U, A.card ≤ k → IsIrreducibleCoveringSet A →
    ∀ e ∈ ledger U k r, e.support ⊆ A → e ∈ H

def reports (U : Mask) (k : ℕ) (P : Collection) :=
  ∀ S, S ∈ P ↔ S ⊆ U ∧ S.card ≤ k ∧ IsIrreducibleCoveringSet S

theorem intercepted (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (j : packet φ U k r H s) (g : complete U k r H) (a : A ⊆ U)
    (b : A.card ≤ k) (p : IsIrreducibleCoveringSet A) : ∃ T ∈ s.1, T ⊆ A := by
  by_contra! h
  exact no_origin_reader η v a p.1 b r (response φ s.2) fun e m z =>
    j.1.2.2 _ (g _ a b p _ m z) (fun i y f => h i y (f.trans z))

theorem early (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (j : packet φ U k r H s) (g : complete U k r H)
    (w : ∀ A ∈ s.1, IsCoveringSet A) : reports U k s.1 := by
  intro S
  constructor
  · intro l
    obtain ⟨b,t,rfl⟩ := (j.2.2.1 _ l).1
    have q := (entry_iff.mp (j.2.1 t)).1
    refine ⟨q.1,q.2,w _ l,fun A m c => ?_⟩
    obtain ⟨B,h,p⟩ := reduce_to_irreducible c
    have u := h.trans m.1
    obtain ⟨T,y,z⟩ := intercepted η v j g (u.trans q.1) ((card_le_card u).trans q.2) p
    exact j.2.2.2 _ y _ l ⟨z.trans u,fun d => m.2 (d.trans (z.trans h))⟩
  rintro ⟨a,b,c⟩
  obtain ⟨T,y,z⟩ := intercepted η v j g a b c
  have t : S ⊆ T := Classical.byContradiction fun p => c.2 T ⟨z,p⟩ (w _ y)
  rwa [Subset.antisymm t z]

theorem guaranteed (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (j : packet φ U k (k+1) H s) (g : complete U k (k+1) H) : reports U k s.1 :=
  early η v j g (fun A m => (j.2.2.1 A m).2 rfl)

theorem same_replies (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (j : packet φ U k r H s) (g : complete U k r H) :
    reports U k s.1 ↔ ∀ A ∈ s.1, IsCoveringSet A :=
  ⟨fun f A m => ((f A).mp m).2.2.1,early η v j g⟩

end Erdos1189.Sweep
