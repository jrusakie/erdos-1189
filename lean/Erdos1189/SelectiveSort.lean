import Erdos1189.SelectiveThin
namespace Erdos1189.Selective
open Finset
noncomputable section
open scoped Classical
variable {α V : Type} [AddCommGroup V] [Module ℚ V] {l : List α} {x y : α}
    {f : α → V} {c : α → ℚ}

/-! Optimize the price of a vector that survives an arbitrary
linear continuation. Ties in the priority order are harmless. -/

def order (c : α → ℚ) (l : List α) :=
  l.mergeSort (fun x y => decide (c x ≤ c y))

def keep (f : α → V) (c : α → ℚ) (l : List α) := thin f (order c l)

theorem kept (m : x ∈ keep f c l) : x ∈ l := List.mem_mergeSort.mp (member m)

theorem sorted (c : α → ℚ) (l : List α) :
    (order c l).Pairwise (fun i j => c i ≤ c j) := by
  have g := List.pairwise_mergeSort (le:=fun x y => decide (c x ≤ c y))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ a b => a.trans b)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _) l
  exact g.imp fun h => of_decide_eq_true h

theorem witness (g : V →ₗ[ℚ] ℚ) (w : f x ∈ span f l) (q : g (f x) ≠ 0) :
    ∃ y ∈ l, g (f y) ≠ 0 := by
  by_contra! p
  have h : span f l ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,m,rfl⟩
    exact p y m
  exact q (h w)

theorem substitute (p : l.Pairwise (fun i j => c i ≤ c j)) (g : V →ₗ[ℚ] ℚ)
    (m : x ∈ l) (q : g (f x) ≠ 0) :
    ∃ y ∈ thin f l, c x ≤ c y ∧ g (f y) ≠ 0 := by
  induction l with
  | nil => exact (List.not_mem_nil m).elim
  | cons z l ih =>
    obtain ⟨t,d⟩ := List.pairwise_cons.mp p
    rcases List.mem_cons.mp m with e|n
    · subst z
      obtain ⟨y,j,k⟩ := witness g (represented x f l) q
      refine ⟨y,j,?_,k⟩
      rcases List.mem_cons.mp (member j) with rfl|a
      · exact le_rfl
      exact t y a
    obtain ⟨y,j,k,w⟩ := ih d n
    exact ⟨y,tail z j,k,w⟩

theorem optimal (c : α → ℚ) (g : V →ₗ[ℚ] ℚ) (m : x ∈ l) (q : g (f x) ≠ 0) :
    ∃ y ∈ keep f c l, c x ≤ c y ∧ g (f y) ≠ 0 :=
  substitute (sorted _ _) g (List.mem_mergeSort.mpr m) q

theorem width [Module.Finite ℚ V] (f : α → V) (c : α → ℚ) (l : List α) :
    (keep f c l).length ≤ Module.finrank ℚ V :=
  size f (order c l)

end
end Erdos1189.Selective
