import Erdos1189.LocalTrain
/-! An evaluator returning an optimal support. Its height agrees with every
admissible min-max answer, even on a box in which no such set exists. -/
namespace Erdos1189.Transport.Direct
open Finset Grid
variable {A B C D G M R U T : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

def insideBox (k x : ℕ) := (assess k x).2.1

theorem final_data (k x : ℕ) :
    Positive k (assess k x).1 ∧ Terminal k x (assess k x).1 (insideBox k x) := by
  obtain ⟨F,w⟩ := finite_rep k x
  obtain ⟨s,t,_⟩ := assess_ok w
  exact ⟨short_ok w s,t⟩

theorem no_answer (h : insideBox k x = none) :
    ∀ n ∈ largestModulus k, x < n := by
  obtain ⟨s,t⟩ := final_data k x
  rw [h] at t
  exact survey_none s t

theorem optimal (h : insideBox k x = some A) :
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ height A ≤ x ∧
      IsLeast (largestModulus k) (height A) := by
  obtain ⟨s,t⟩ := final_data k x
  rw [h] at t
  change A ∈ survey k (assess k x).1 (pool x) ∧ A.card = k at t
  obtain ⟨v,u,g⟩ := survey_first s t.1 t.2
  exact ⟨v,t.2,u,g⟩

theorem box_eq (k x : ℕ) : (insideBox k x).map height = orders k x k := by
  cases h : insideBox k x with
  | none =>
    cases t : orders k x k with
    | none => rfl
    | some n =>
      obtain ⟨l,e⟩ := (orders_iff (le_refl k)).mp t
      exact ((no_answer h n l.1).not_ge e).elim
  | some A =>
    obtain ⟨_,_,u,l⟩ := optimal h
    exact ((orders_iff (le_refl k)).mpr ⟨l,u⟩).symm

def search (k : ℕ) : ℕ → ℕ → Option Mask
  | 0,x => insideBox k x
  | n+1,x =>
    match insideBox k x with
    | none => search k n (2*x)
    | some A => some A

theorem search_eq (k n x : ℕ) :
    (search k n x).map height = searchOrders k n x := by
  induction n generalizing x with
  | zero => exact box_eq _ _
  | succ n ih =>
    rw [search,searchOrders,←box_eq]
    cases insideBox k x with
    | none => exact ih _
    | some A => rfl

theorem search_ok (m : search k n x = some A) :
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ IsLeast (largestModulus k) (height A) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨a,b,_,l⟩ := optimal (x:=x) m
    exact ⟨a,b,l⟩
  | succ n ih =>
    rw [search] at m
    split at m
    next => exact ih m
    next B h =>
      obtain rfl := Option.some.inj m
      obtain ⟨a,b,_,l⟩ := optimal h
      exact ⟨a,b,l⟩

def solve (k : ℕ) := if 5 ≤ k then search k k (k+1) else none

def evaluate (k : ℕ) := (solve k).map height

theorem equal_minimax (k : ℕ) : evaluate k = hallValue k := by
  unfold evaluate solve hallValue
  split
  · exact search_eq _ _ _
  · rfl

theorem decisive (h : 5 ≤ k) :
    ∃ A, solve k = some A ∧ IsIrreducibleCoveringSet A ∧
      A.card = k ∧ IsLeast (largestModulus k) (height A) := by
  obtain ⟨n,e,_⟩ := hallValue_exact h
  rw [←equal_minimax,evaluate] at e
  cases q : solve k with
  | none => simp [q] at e
  | some A =>
    rw [solve,ite_eq_left h] at q
    exact ⟨_,rfl,search_ok q⟩

end Erdos1189.Transport.Direct
