import Erdos1189.Paired
import Erdos1189.Arithmetic

/-! A capped transfer needs no catalogue of covering supports.
Return an empty family or a singleton of minimum size. -/
namespace Erdos1189.Grid.Scalar
open Finset
variable {A B D U : Mask} {k i : ℕ}

def has (k i : ℕ) (D : Mask) :=
  feasible (range (period D)) D i (threshold k) (cuts (width k))
instance (k i D) : Decidable (has k i D) := by unfold has; infer_instance

theorem has_iff (v : ∀ a ∈ D, 1 < a) :
    has k i D ↔ ∃ A ⊆ D, A.card ≤ i ∧ IsCoveringSet A := by
  rw [has,feasible_iff]
  exact exists_congr fun A => and_congr_right fun s =>
    and_congr_right fun _ => period_iff v s

def sizes (k : ℕ) (D : Mask) :=
  (range (k+1)).filter fun i => has k i D

theorem size_mem (v : ∀ a ∈ D, 1 < a) :
    i ∈ sizes k D ↔ i ≤ k ∧ ∃ A ⊆ D, A.card ≤ i ∧ IsCoveringSet A := by
  simp only [sizes,mem_filter,mem_range,Nat.lt_succ_iff,has_iff v]

def smallest (k : ℕ) (D : Mask) (h : (sizes k D).Nonempty) :=
  let n := (sizes k D).min' h
  one (fun U => feasible (range (period D)) U n (threshold k) (cuts (width k))) D

theorem smallest_ok (v : ∀ a ∈ D, 1 < a) (h : (sizes k D).Nonempty) :
    smallest k D h ⊆ D ∧ (smallest k D h).card ≤ k ∧ IsCoveringSet (smallest k D h) ∧
    ∀ A ⊆ D, A.card ≤ k → IsCoveringSet A → (smallest k D h).card ≤ A.card := by
  let n := (sizes k D).min' h
  have m : n ∈ sizes k D := min'_mem _ _
  have ok : has k n D := (mem_filter.mp m).2
  obtain ⟨s,c,p⟩ := one_ok
    (Q:=fun U => feasible (range (period D)) U n (threshold k) (cuts (width k)))
    (R:=fun A => A.card ≤ n ∧ Possible (range (period D)) A)
    (fun _ => feasible_iff) (U:=D) ok
  exact ⟨s,c.trans ((size_mem v).mp m).1,(period_iff v s).mp p,
    fun A t l w => c.trans (min'_le _ _ ((size_mem v).mpr ⟨l,A,t,le_rfl,w⟩))⟩

def takeOne (k : ℕ) (D : Mask) : Collection :=
  if h : (sizes k D).Nonempty then {smallest k D h} else ∅

theorem singleton_bound (k : ℕ) (D : Mask) : (takeOne k D).card ≤ 1 := by
  unfold takeOne; split <;> simp

theorem take_ok (v : ∀ a ∈ D, 1 < a) (m : B ∈ takeOne k D) :
    B ⊆ D ∧ B.card ≤ k ∧ IsCoveringSet B ∧
    ∀ A ⊆ D, A.card ≤ k → IsCoveringSet A → B.card ≤ A.card := by
  unfold takeOne at m
  split at m
  · rw [mem_singleton.mp m]
    exact smallest_ok v _
  · contradiction

theorem take_nonempty (v : ∀ a ∈ D, 1 < a) (s : A ⊆ D) (c : A.card ≤ k)
    (w : IsCoveringSet A) : (takeOne k D).Nonempty := by
  have h : (sizes k D).Nonempty := ⟨k,(size_mem v).mpr ⟨le_rfl,A,s,c,w⟩⟩
  simp [takeOne,h]

end Erdos1189.Grid.Scalar
