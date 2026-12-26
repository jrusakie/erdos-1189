import Erdos1189.PrimeAnswer
/-! Transpose rows, generated from their at most 2^k predecessors.
No ambient pool or period is used by this operation. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

def corner (e : Index) (S : Mask) : Index :=
  let f (i : ℕ) := e i - if i ∈ S then 1 else 0
  ⟨e.support.filter (fun i => f i ≠ 0),f,by
    intro i
    rw [mem_filter,and_iff_right_iff_imp]
    intro m
    exact Finsupp.mem_support_iff.mpr (fun z => m (by simp [f,z]))⟩

theorem corner_at (S : Mask) (i : ℕ) :
    corner e S i = e i - if i ∈ S then 1 else 0 := rfl

def shape (r : ℕ) (e b : Index) :=
  ∀ i, b i ≤ r ∧ b i ≤ e i ∧ e i ≤ b i + 1

def neighbors (r : ℕ) (e : Index) :=
  (((e.support.sort (· ≤ ·)).sublists.map (fun v => corner e v.toFinset)).dedup).filter
    (fun b => decide (∀ i ∈ e.support, b i ≤ r))

theorem neighbors_distinct (r : ℕ) (e : Index) : (neighbors r e).Nodup :=
  List.Nodup.filter _ (List.nodup_dedup _)

theorem corner_shape :
    (∃ S ⊆ e.support, corner e S = b) ↔ ∀ i, b i ≤ e i ∧ e i ≤ b i + 1 := by
  constructor
  · rintro ⟨S,_,rfl⟩ i
    rw [corner_at]
    split <;> omega
  intro t
  refine ⟨e.support.filter (fun i => b i < e i),filter_subset _ _,?_⟩
  ext i
  simp only [corner_at,mem_filter,Finsupp.mem_support_iff]
  have z := t i
  split <;> omega

theorem mem_neighbors : b ∈ neighbors r e ↔ shape r e b := by
  rw [neighbors,List.mem_filter,List.mem_dedup,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨w,v,rfl⟩,q⟩ i
    have h := corner_shape.mp (show ∃ S ⊆ e.support, corner e S = corner e w.toFinset from
      ⟨w.toFinset,fun i m => (mem_sort _).mp ((List.mem_sublists.mp v).subset
        (List.mem_toFinset.mp m)),rfl⟩) i
    refine ⟨?_,h⟩
    by_cases v : i ∈ e.support
    · exact q _ v
    exact h.1.trans ((Finsupp.notMem_support_iff.mp v).le.trans (Nat.zero_le _))
  intro z
  obtain ⟨S,h,m⟩ := corner_shape.mpr (fun i => (z i).2)
  let w := (e.support.sort (· ≤ ·)).filter fun i => decide (i ∈ S)
  have f : w.toFinset = S := by
    ext i
    simp [w]
    exact fun m => Finsupp.mem_support_iff.mp (h m)
  exact ⟨⟨w,List.mem_sublists.mpr (List.filter_sublist),by rwa [f]⟩,fun i _ => (z i).1⟩

def row (r : ℕ) (e : Index) : Col := (neighbors r e).map fun b => (b,1)

theorem row_mem : (b,1) ∈ row r e ↔ shape r e b := by simp [row,mem_neighbors]

theorem row_ones : ∀ a ∈ row r e, Prod.snd a = 1 := by
  intro a m
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
  rfl

end Erdos1189.Sweep
