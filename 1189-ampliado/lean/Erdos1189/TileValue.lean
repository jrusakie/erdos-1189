import Erdos1189.TileCost
/-! Unrestricted recursion inside disjoint intervals gives the
same pointwise answer as the full generator minimax. -/
namespace Erdos1189.Transport.Tiling
open Finset Grid Direct
variable {A B C D G M R U T S H V Y J K : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

attribute [local irreducible] visit ask

@[irreducible] def initialPool (k x : ℕ) := visit k ((pool x).card+1) ∅ (pool x)

@[irreducible] def valueIn (k x : ℕ) : Option Mask :=
  if h : (initialPool k x).Nonempty then some (readOne (initialPool k x) h) else none

theorem sufficient (m : n ∈ largestModulus k) (t : n ≤ x) :
    ∃ B ∈ initialPool k x, height B ≤ n := by
  obtain ⟨A,h,c,e⟩ := m
  have v := pool_mem h (fun i a => (e.2 a).trans t)
  rw [←(at_height h.1.nonempty).unique e]
  rw [initialPool]
  exact visit_complete (pool_labels x) (Nat.lt_succ_self (pool x).card) h c (empty_subset A) v

theorem primary (m : B ∈ initialPool k x) :
    IsIrreducibleCoveringSet B ∧ B.card = k ∧ height B ≤ x ∧
      IsLeast (largestModulus k) (height B) := by
  have m1 := m
  rw [initialPool] at m1
  obtain ⟨w,c,s⟩ := visit_sound (pool_labels x) m1
  have r : height B ≤ x := height_le fun _ i => (mem_Icc.mp (mem_filter.mp (s i)).1).2
  refine ⟨w,c,r,⟨B,w,c,at_height w.1.nonempty⟩,fun n h => ?_⟩
  rcases le_total n x with t|t
  · obtain ⟨A,a,v⟩ := sufficient h t
    have z : (initialPool k x).card ≤ 1 := by rw [initialPool]; exact visit_small _ _ _ _
    have e : B = A := card_le_one.mp z B m A a
    rwa [e]
  exact r.trans t

theorem succeeds (z : valueIn k x = some A) :
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ height A ≤ x ∧
      IsLeast (largestModulus k) (height A) := by
  unfold valueIn at z
  split at z
  next h =>
    obtain rfl := Option.some.inj z
    exact primary (readOne_info h).1
  · contradiction

theorem value_eq (k x : ℕ) : (valueIn k x).map height = orders k x k := by
  cases h : valueIn k x with
  | none =>
    cases t : orders k x k with
    | none => rfl
    | some n =>
      obtain ⟨l,e⟩ := (orders_iff (le_refl k)).mp t
      obtain ⟨A,m,_⟩ := sufficient l.1 e
      rw [valueIn,dite_eq_left (show (initialPool k x).Nonempty from ⟨A,m⟩)] at h
      contradiction
  | some A =>
    obtain ⟨_,_,u,l⟩ := succeeds h
    exact ((orders_iff (le_refl k)).mpr ⟨l,u⟩).symm

def expandBox (k : ℕ) : ℕ → ℕ → Option Mask
  | 0,x => valueIn k x
  | n+1,x =>
    match valueIn k x with
    | none => expandBox k n (2*x)
    | some A => some A

theorem expandBox_eq (k n x : ℕ) :
    (expandBox k n x).map height = searchOrders k n x := by
  induction n generalizing x with
  | zero => exact value_eq _ _
  | succ n ih =>
    rw [expandBox,searchOrders,←value_eq]
    cases valueIn k x with
    | none => exact ih _
    | some A => rfl

theorem expandBox_ok (m : expandBox k n x = some A) :
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ IsLeast (largestModulus k) (height A) := by
  induction n generalizing x with
  | zero =>
    rw [expandBox] at m
    obtain ⟨a,b,_,l⟩ := succeeds m
    exact ⟨a,b,l⟩
  | succ n ih =>
    rw [expandBox] at m
    split at m
    next => exact ih m
    next B h =>
      obtain rfl := Option.some.inj m
      obtain ⟨a,b,_,l⟩ := succeeds h
      exact ⟨a,b,l⟩

def compute (k : ℕ) := if 5 ≤ k then expandBox k k (k+1) else none

theorem computed_height (k : ℕ) : (compute k).map height = hallValue k := by
  unfold compute hallValue
  split
  · exact expandBox_eq _ _ _
  · rfl

theorem compute_exact (h : 5 ≤ k) :
    ∃ A, compute k = some A ∧ IsIrreducibleCoveringSet A ∧ A.card = k ∧
      IsLeast (largestModulus k) (height A) ∧ height A = (erdos_1189.parts.ii.answer k).1 := by
  obtain ⟨n,e,_⟩ := hallValue_exact h
  have g := (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1
  rw [←computed_height] at e
  cases q : compute k with
  | none => simp [q] at e
  | some A =>
    rw [compute,ite_eq_left h] at q
    obtain ⟨a,b,c⟩ := expandBox_ok q
    exact ⟨_,rfl,a,b,c,c.unique g⟩

end Erdos1189.Transport.Tiling
