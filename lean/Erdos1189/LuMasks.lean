import Erdos1189.LuReach
import Erdos1189.LvCalls
import Erdos1189.LwPoint

/-! The two-hit trace can be taken on any part of the list in any order.
Counting uses all assignments, even ones discarded before the sweep. -/
namespace Erdos1189.Sieved.Meter.Census
open Finset Filter Grid Fixed Shell
open scoped Classical
noncomputable section

def losses (k : ℕ) :=
  ((calls k).filter (fun D => k ≤ D.card ∧ ¬ IsCoveringSet D)).toFinset

def observed (k : ℕ) :=
  (layers (finalStock k) k).filter (fun A =>
    ∃ D ∈ calls k, ∃ ds : List ℕ, (∀ i ∈ ds, i ∈ D) ∧
      ∃ (z : ℕ) (a : Grid.Choice), A = D \ Point.seen z a ds)

def includeAll (k b : ℕ) := shadow k b ∪ observed k

variable {k b : ℕ} {D A : Mask}

theorem loss_budget (l : 5 ≤ k) (u : finalStock k ⊆ Icc 1 (4*k)) :
    ((losses k).biUnion Point.records).card ≤ 25*k^2 * (Meter.search k).1.2 := by
  have t : (losses k).card ≤ (Meter.search k).1.2 := by
    rw [← paid l]
    exact Multiset.toFinset_card_le _
  rw [mul_comm (25*k^2)]
  refine le_trans (card_biUnion_le_card_mul _ _ (25*k^2) ?_) (Nat.mul_le_mul_right _ t)
  intro D h
  obtain ⟨m,r,_⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp h)
  exact Point.bound l (inside l m r).1 u

theorem included (l : 5 ≤ k) :
    includeAll k b ⊆ shadow k b ∪ (losses k).biUnion Point.records := by
  intro A h
  rcases mem_union.mp h with u | v
  · exact mem_union_left _ u
  obtain ⟨f,D,m,ds,t,z,a,rfl⟩ := mem_filter.mp v
  have s := (mem_layers.mp f).2.1.trans (card_le_card sdiff_subset)
  by_cases w : IsCoveringSet D
  · exact mem_union_left _ (win_mem f sdiff_subset w (inside l m s).2)
  exact mem_union_right _ (mem_biUnion.mpr ⟨D,
    Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨m,s,w⟩), Point.occurs t z a⟩)

theorem count (l : 5 ≤ k) (u : finalStock k ⊆ Icc 1 (4*k)) :
    (includeAll k b).card ≤ (shadow k b).card + 25*k^2 * (Meter.search k).1.2 :=
  (card_le_card (included l)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (loss_budget l u) _))

theorem outside (l : 5 ≤ k) (h : D ∈ calls k) (m : A ∈ layers (finalStock k) k)
    (s : A ⊆ D) (n : A ∉ includeAll k b) :
    ∀ W, IsCoveringSet W → ∃ d ∈ W, d ∈ Icc 2 b ∧ d ∉ D := by
  obtain ⟨v,u⟩ := inside l h ((mem_layers.mp m).2.1.trans (card_le_card s))
  intro W w
  by_contra e
  apply n
  exact mem_union_left _ (mem_filter.mpr ⟨m,D,s,fun i t => Hull.valid _ i (v t),
    ⟨W,w,disjoint_left.mpr fun d p q => e ⟨d,p,mem_sdiff.mp q⟩⟩,u⟩)

end
end Erdos1189.Sieved.Meter.Census
