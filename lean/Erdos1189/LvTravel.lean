import Erdos1189.LvGate

/-! Add the reports of all admitted children, with their multiplicities.
The same decomposition works for both denial and mark counts. -/
namespace Erdos1189.Sieved.Meter.Census
open Finset Grid Fixed Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

variable {k n : ℕ} {R D : Mask}

theorem nil_exact (k : ℕ) : Exact k 0 0 0 := by
  simp [Exact,Pruned.denials]

theorem Exact.add {L M : Multiset Mask} {a b c d : ℕ} (h : Exact k L a b)
    (u : Exact k M c d) : Exact k (L+M) (a+c) (b+d) := by
  refine ⟨?_,?_,fun A m s => ?_⟩
  · rw [Pruned.denials,Multiset.filter_add,Multiset.card_add]
    exact congrArg₂ Nat.add h.1 u.1
  · rw [Multiset.map_add,Multiset.sum_add,h.2.1,u.2.1]
  · rcases Multiset.mem_add.mp m with e|e
    · exact h.2.2 A e s
    · exact u.2.2 A e s

theorem Exact.sum {T : Finset Rect} {L : Rect → Multiset Mask} {a b : Rect → ℕ}
    (h : ∀ i ∈ T, Exact k (L i) (a i) (b i)) :
    Exact k (∑ i ∈ T, L i) (∑ i ∈ T, a i) (∑ i ∈ T, b i) := by
  induction T using Finset.induction_on with
  | empty => simpa only [sum_empty] using nil_exact k
  | @insert i T m ih =>
    rw [sum_insert m,sum_insert m,sum_insert m]
    exact (h i (mem_insert_self ..)).add (ih (fun _ e => h _ (mem_insert_of_mem e)))

def branchCalls (k : ℕ) : ℕ → Mask → Mask → Multiset Mask
  | 0,_,_ => 0
  | n+1,R,D =>
    let z := Pruned.gate Gc.test k D
    match z.1.1 with
    | none => z.1.2
    | some G =>
      if G.card = k then z.1.2
      else z.1.2 + ∑ B ∈ Pruned.kept k G R D z.2.1, branchCalls k n B.1 B.2

attribute [local irreducible] branchCalls Pruned.gate Pruned.travel Pruned.gather2
  Outer.gate Outer.travel Outer.gather3

theorem branch_exact (l : 5 ≤ k) (s : D ⊆ finalStock k) (t : k ≤ D.card) :
    Exact k (branchCalls k n R D) (Pruned.travel Gc.test k n R D).2
      (Outer.travel Meter.test k n R D).2 := by
  induction n generalizing R D with
  | zero =>
    rw [branchCalls,Pruned.travel,Outer.travel]
    exact nil_exact k
  | succ n ih =>
    have a := gate_exact l s t
    rw [branchCalls,Pruned.travel,Outer.travel]
    dsimp only
    rw [Outer.gate_eq,Meter.test_votes]
    cases (Pruned.gate Gc.test k D).1.1 with
    | none => exact a
    | some G =>
      dsimp only
      split
      · exact a
      · simp only [Pruned.kept,Pruned.gather2_count,Outer.gather3_cost]
        refine a.add (Exact.sum fun B m => ?_)
        obtain ⟨i,p⟩ := mem_filter.mp m
        obtain ⟨d,_,rfl⟩ := mem_image.mp i
        exact ih (((shrink _).trans (erase_subset _ _)).trans s) p.2.2

end
end Erdos1189.Sieved.Meter.Census
