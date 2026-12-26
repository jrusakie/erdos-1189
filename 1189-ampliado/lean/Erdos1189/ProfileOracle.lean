import Erdos1189.ProfileCore
namespace Erdos1189.Profile
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}
variable {f : ℕ → Mask} {Q : Mask → Prop} [DecidablePred Q] {B : Raw R} {M : List Index}
    {G : Mask} {y₀ : Index}

/-! Comparison with the abstract hereditary decision, without assuming
that periods or the full matrices have been formed. -/

theorem representable (h : Down Q) (U : Mask) : ∃ P, represents Q U P := by
  refine ⟨U.powerset.filter (fun S => ¬Q S),fun S u => ⟨?_,?_⟩⟩
  · intro t T m a
    exact (mem_filter.mp m).2 (h _ _ a t)
  intro j
  exact Classical.byContradiction fun z =>
    j S (mem_filter.mpr ⟨mem_powerset.mpr u,z⟩) Subset.rfl

theorem oracle (d : respects f Q) (h : Down Q) (a : Global.adequate k x r)
    (s : U ⊆ Sweep.stock k x) :
    live k r Q f U = true ↔ ∃ S ⊆ U, S.card ≤ k ∧ Q S ∧ IsCoveringSet S := by
  obtain ⟨P,t⟩ := representable h U
  rw [decision d t,Global.oracle a s]
  exact ⟨fun ⟨S,u,m,n,b⟩ => ⟨S,u,m,(t _ u).mpr n,b⟩,
    fun ⟨S,u,m,n,b⟩ => ⟨S,u,m,(t _ u).mp n,b⟩⟩

def feasible (k x r : ℕ) (Q : Mask → Prop) [DecidablePred Q] (f : ℕ → Mask) (D : Mask) :=
  live k r Q f (D ∩ core k x) = true

instance (k x r : ℕ) (Q : Mask → Prop) [DecidablePred Q] (f : ℕ → Mask) (D : Mask) :
    Decidable (feasible k x r Q f D) := by
  unfold feasible; infer_instance

theorem feasible_iff (d : respects f Q) (h : Down Q) (a : Global.adequate k x r) (D : Mask) :
    feasible k x r Q f D ↔ possible Q (Row.stock k x) D := by
  rw [feasible,oracle d h a (inter_subset_right.trans (contained k x)),Row.stock,possible_iff (pool_labels _) h]
  constructor
  · rintro ⟨S,g,b,p,c⟩
    obtain ⟨T,m,l⟩ := reduce_to_irreducible c
    have t : T ⊆ Sweep.stock k x := m.trans (g.trans (inter_subset_right.trans (contained k x)))
    refine ⟨T,m.trans (g.trans inter_subset_left),⟨pool_mem l ?_,(card_le_card m).trans b,l.1⟩,
      h _ _ m p⟩
    exact fun _ u => (mem_Icc.mp (mem_filter.mp (t u)).1).2
  rintro ⟨S,g,⟨w,b,c⟩,p⟩
  obtain ⟨T,m,l⟩ := reduce_to_irreducible c
  have t := (card_le_card m).trans b
  have v := kept (x:=x) l t (fun _ u => (mem_Icc.mp (mem_filter.mp (w (m u))).1).2)
  exact ⟨T,subset_inter (m.trans g) v,t,h _ _ m p,l.1⟩

theorem ask_iff (d : respects f Q) (h : Down Q) (a : Global.adequate k x r) :
    feasible k x r Q f (pool x) ↔ screen Q (Row.stock k x) = true := by
  rw [feasible_iff d h a,Row.stock,possible_iff (pool_labels _) h,screen_iff (pool_labels _) h]
  exact ⟨fun ⟨S,m,⟨_,b,p⟩,v⟩ => ⟨S,m,b,v,p⟩,
    fun ⟨S,m,b,v,p⟩ => ⟨S,m,⟨m,b,p⟩,v⟩⟩

end Erdos1189.Profile
