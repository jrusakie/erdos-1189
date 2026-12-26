import Erdos1189.LcSearch

/-! A large scan can take place only after the front has lost.
Further erasures can only make that front smaller. -/
namespace Erdos1189.Sieved.Meter.Census
open Finset Grid Fixed Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k : ℕ} {D A : Mask}

theorem gate_inside (l : 5 ≤ k) (s : D ⊆ finalStock k) (t : k ≤ D.card)
    (h : A ∈ (Pruned.gate Gc.test k D).1.2) (c : k ≤ A.card) :
    A ⊆ finalStock k ∧ ¬ IsCoveringSet (front k A) := by
  rw [Pruned.gate_eq t] at h
  have r := (node_inside h).1
  refine ⟨r.trans s, fun cover => ?_⟩
  have v : ∀ i ∈ front k D, 1 < i := fun i m => Hull.valid _ i (s (mem_inter.mp m).1)
  have w := extend_cover cover v (show front k A ⊆ front k D from inter_subset_inter r Subset.rfl)
  have b := (Gc.test_ok k (front k D) v).1.mpr w
  simp only [node,b,↓reduceIte] at h
  split at h
  · simp at h
  · obtain rfl := Multiset.mem_singleton.mp h
    exact (front_lt l).not_ge c

/-- Two additive counters and the restriction on every large occurrence. -/
def Exact (k : ℕ) (L : Multiset Mask) (b c : ℕ) : Prop :=
  Pruned.denials k L = b ∧
  (L.map (fun A => (Meter.test k A).2)).sum = c ∧
  ∀ A ∈ L, k ≤ A.card → A ⊆ finalStock k ∧ ¬ IsCoveringSet (front k A)

theorem gate_exact (l : 5 ≤ k) (s : D ⊆ finalStock k) (t : k ≤ D.card) :
    Exact k (Pruned.gate Gc.test k D).1.2 (Pruned.gate Gc.test k D).2.2
      (Outer.gate Meter.test k D).2 := by
  have v : ∀ i ∈ D, 1 < i := fun i m => Hull.valid _ i (s m)
  refine ⟨(Pruned.gate_count Gc.test_ok v t l).symm,?_,fun _ h => gate_inside l s t h⟩
  rw [Outer.gate_cost,Outer.gate_eq,Meter.test_votes]

end
end Erdos1189.Sieved.Meter.Census
