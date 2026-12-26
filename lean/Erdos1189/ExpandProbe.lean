import Erdos1189.Dry

/-! The wide query. Either implementation may be chosen at each call.
An arithmetic extremal k-set is used only as a seed. We query the
maximal enlargement, retaining the original degree cap k. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B D U : Mask} {d e k x : ℕ} {P N F : Collection}

def compact (U : Mask) (P N : Collection) : Prop :=
  slots U P N + 2^(P.card+N.card) ≤ U.card
instance (U P N) : Decidable (compact U P N) := by unfold compact; infer_instance

def chooseProbe (k : ℕ) (U : Mask) (P N : Collection) :=
  if compact U P N then binaryProbe k U P N else probe k U P N

def wide (k : ℕ) (U : Mask) (P N : Collection) :=
  (chooseProbe k U P N).map (spread U P U.card)

theorem wide_none : wide k U P N = none ↔ Screen k U P N := by
  simp only [wide,Option.map_eq_none_iff,chooseProbe]
  split
  · exact binary_none
  · exact probe_none

theorem wide_ok (v : ∀ i ∈ U, 1 < i) (e : wide k U P N = some D) :
    Extreme U P D ∧ k ≤ D.card ∧ ¬excludedBy N D := by
  obtain ⟨A,m,rfl⟩ := Option.map_eq_some_iff.mp e
  have r : Rim k U P A ∧ ¬excludedBy N A := by
    unfold chooseProbe at m
    split at m
    · exact binary_ok v m
    · exact probe_ok v m
  obtain ⟨s,t⟩ := spread_ok (f:=U.card) v r.1 (by omega)
  exact ⟨t,r.1.1.2.1.ge.trans (card_le_card s),fun n => r.2 ((sub_leads s).excluded n)⟩

/-- Intrinsic boundary. These sets contain no small winning subset,
but every strict increase has a winner strictly smaller than k. -/
def Edge (k : ℕ) (U D : Mask) :=
  D ⊆ U ∧ k ≤ D.card ∧ Dry k D ∧
  ∀ B ⊆ U, Leads D B → B ≠ D → ∃ A ⊆ B, A.card < k ∧ IsCoveringSet A

noncomputable def edges (k : ℕ) (U : Mask) : Collection := by
  classical
  exact U.powerset.filter (Edge k U)

theorem edge_mem : D ∈ edges k U ↔ Edge k U D := by
  classical
  exact ⟨fun m => (mem_filter.mp m).2,fun e => mem_filter.mpr ⟨mem_powerset.mpr e.1,e⟩⟩

theorem edges_quiet (v : ∀ i ∈ U, 1 < i) (s : N ⊆ edges k U) : Quiet k N := by
  intro D m
  obtain ⟨b,_,h,_⟩ := edge_mem.mp (s m)
  exact ⟨fun _ j => v _ (b j),h⟩

theorem new_edge (v : ∀ i ∈ U, 1 < i) (p : Positive k P)
    (e : wide k U P N = some D) (empty : ¬(batch k D).Nonempty) :
    D ∈ edges k U ∧ D ∉ N := by
  obtain ⟨⟨s,_,r⟩,l,t⟩ := wide_ok v e
  refine ⟨edge_mem.mpr ⟨s,l,(batch_empty (fun _ m => v _ (s m))).mp empty,?_⟩,
    fun m => t ⟨D,m,sub_leads Subset.rfl⟩⟩
  intro B b u n
  have h : blockedBy P B := Classical.byContradiction fun z => n (r B b z u)
  obtain ⟨C,c,g⟩ := h
  obtain ⟨A,a,i,w⟩ := g.transfer (p C c).1 (fun _ m => v _ (b m))
  exact ⟨A,a,i.trans_lt (p C c).2,w⟩

end Erdos1189.Transport
