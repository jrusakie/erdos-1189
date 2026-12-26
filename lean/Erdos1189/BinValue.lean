import Erdos1189.BinSurvey
/-! Read the certificate or continue doubling. -/
namespace Erdos1189.Transport.Split
open Finset Grid Direct Tiling
variable {A B C D G M R U T S H V Y J K : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

attribute [local irreducible] survey Grid.Stream.query

@[irreducible] def boxAt (k x : ℕ) := survey k ((pool x).card+1) ∅ (pool x)

@[irreducible] def readBox (k x : ℕ) : Option Mask :=
  if h : (boxAt k x).Nonempty then some (readOne (boxAt k x) h) else none

theorem lowerBox (m : n ∈ largestModulus k) (t : n ≤ x) :
    ∃ B ∈ boxAt k x, height B ≤ n := by
  obtain ⟨A,h,c,e⟩ := m
  have v := pool_mem h (fun i a => (e.2 a).trans t)
  rw [←(at_height h.1.nonempty).unique e]
  rw [boxAt]
  exact survey_complete (pool_labels x) (Nat.lt_succ_self (pool x).card) h c (empty_subset A) v

theorem first (m : B ∈ boxAt k x) :
    IsIrreducibleCoveringSet B ∧ B.card = k ∧ height B ≤ x ∧
      IsLeast (largestModulus k) (height B) := by
  have m1 := m
  rw [boxAt] at m1
  obtain ⟨w,c,s⟩ := survey_sound (pool_labels x) m1
  have r : height B ≤ x := height_le fun _ i => (mem_Icc.mp (mem_filter.mp (s i)).1).2
  refine ⟨w,c,r,⟨B,w,c,at_height w.1.nonempty⟩,fun n h => ?_⟩
  rcases le_total n x with t|t
  · obtain ⟨A,a,v⟩ := lowerBox h t
    have z : (boxAt k x).card ≤ 1 := by rw [boxAt]; exact survey_small _ _ _ _
    have e : B = A := card_le_one.mp z B m A a
    rwa [e]
  exact r.trans t

theorem read_result (z : readBox k x = some A) :
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ height A ≤ x ∧
      IsLeast (largestModulus k) (height A) := by
  unfold readBox at z
  split at z
  next h =>
    obtain rfl := Option.some.inj z
    exact first (readOne_info h).1
  · contradiction

theorem eq_minimax (k x : ℕ) : (readBox k x).map height = orders k x k := by
  cases h : readBox k x with
  | none =>
    cases t : orders k x k with
    | none => rfl
    | some n =>
      obtain ⟨l,e⟩ := (orders_iff (le_refl k)).mp t
      obtain ⟨A,m,_⟩ := lowerBox l.1 e
      rw [readBox,dite_eq_left (show (boxAt k x).Nonempty from ⟨A,m⟩)] at h
      contradiction
  | some A =>
    obtain ⟨_,_,u,l⟩ := read_result h
    exact ((orders_iff (le_refl k)).mpr ⟨l,u⟩).symm

def expand (k : ℕ) : ℕ → ℕ → Option Mask
  | 0,x => readBox k x
  | n+1,x =>
    match readBox k x with
    | none => expand k n (2*x)
    | some A => some A

theorem expand_height (k n x : ℕ) :
    (expand k n x).map height = searchOrders k n x := by
  induction n generalizing x with
  | zero => exact eq_minimax _ _
  | succ n ih =>
    rw [expand,searchOrders,←eq_minimax]
    cases readBox k x with
    | none => exact ih _
    | some A => rfl

theorem expand_sound (m : expand k n x = some A) :
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ IsLeast (largestModulus k) (height A) := by
  induction n generalizing x with
  | zero =>
    rw [expand] at m
    obtain ⟨a,b,_,l⟩ := read_result m
    exact ⟨a,b,l⟩
  | succ n ih =>
    rw [expand] at m
    split at m
    next => exact ih m
    next B h =>
      obtain rfl := Option.some.inj m
      obtain ⟨a,b,_,l⟩ := read_result h
      exact ⟨a,b,l⟩

def solve (k : ℕ) := if 5 ≤ k then expand k k (k+1) else none

theorem height_value (k : ℕ) : (solve k).map height = hallValue k := by
  unfold solve hallValue
  split
  · exact expand_height _ _ _
  · rfl

theorem returns (h : 5 ≤ k) :
    ∃ A, solve k = some A ∧ IsIrreducibleCoveringSet A ∧ A.card = k ∧
      IsLeast (largestModulus k) (height A) ∧ height A = (erdos_1189.parts.ii.answer k).1 := by
  obtain ⟨n,e,_⟩ := hallValue_exact h
  have g := (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1
  rw [←height_value] at e
  cases q : solve k with
  | none => simp [q] at e
  | some A =>
    rw [solve,ite_eq_left h] at q
    obtain ⟨a,b,c⟩ := expand_sound q
    exact ⟨_,rfl,a,b,c,c.unique g⟩

end Erdos1189.Transport.Split
