import Erdos1189.RegisterAlgebra
namespace Erdos1189.Register
open Finset Matrix
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]

/-! Add independent machines and embed deterministic updates as matrices. -/

variable (M : ℕ → Machine K α)

def total : List ℕ → Machine K α
  | [] => zero K α
  | i::u => plus (M i) (total u)

theorem total_score (a : ℕ → α) (v : List ℕ) (d : u.Nodup) :
    score (total M u) v a = ∑ i ∈ u.toFinset, score (M i) v a := by
  induction u with
  | nil => simp [total,score_zero]
  | cons i u ih =>
    obtain ⟨f,n⟩ := List.nodup_cons.mp d
    rw [total,plus_score,ih n,List.toFinset_cons,sum_insert (by simpa using f)]

theorem total_width (d : u.Nodup) : width (total M u) = ∑ i ∈ u.toFinset, width (M i) := by
  induction u with
  | nil =>
    rw [total,List.toFinset_nil,sum_empty]
    exact (Fintype.card_eq_zero : Fintype.card Empty = 0)
  | cons i u ih =>
    obtain ⟨f,n⟩ := List.nodup_cons.mp d
    rw [total,(widths _ _).1,ih n,List.toFinset_cons,sum_insert (by simpa using f)]

variable (s : S₀) (f : ℕ → α → S₀ → S₀) (y : S₀ → K)

def walk : Machine K α where
  state := S₀
  first t := if s = t then 1 else 0
  turn i a := Matrix.of (fun t v => if f i a t = v then 1 else 0)
  last := y

def path (a : ℕ → α) : List ℕ → S₀ → S₀
  | [],t => t
  | i::u,t => path a u (f i (a i) t)

theorem walk_read (a : ℕ → α) (u : List ℕ) (t : S₀) :
    read (walk s f y) a u t = y (path f a u t) := by
  induction u generalizing t with
  | nil => rfl
  | cons i u ih =>
    rw [read,path,←ih]
    simp [walk,mulVec,dotProduct,ite_mul]
    exact fun h => (h (mem_univ _)).elim

theorem walk_score (a : ℕ → α) (u : List ℕ) :
    score (walk s f y) u a = y (path f a u s) := by
  rw [score,←walk_read s f y a u s]
  simp [walk,dotProduct,ite_mul]
  exact fun h => (h (mem_univ _)).elim

def allOf (K : Type) [Field K] (g : ℕ → α → Prop) : Machine K α :=
  walk true (fun i a t => t && decide (g i a)) (fun b => if b then 1 else 0)

theorem all_path (g : ℕ → α → Prop) (a : ℕ → α) (t : Bool) (u : List ℕ) :
    path (fun i x (b : Bool) => b && decide (g i x)) a u t = true ↔
      t = true ∧ ∀ i ∈ u, g i (a i) := by
  induction u generalizing t with
  | nil => simp [path]
  | cons i u ih => simp [path,ih,and_assoc]

theorem all_score (g : ℕ → α → Prop) (a : ℕ → α) (u : List ℕ) :
    score (allOf K g) u a = if (∀ i ∈ u, g i (a i)) then 1 else 0 := by
  simp [allOf,walk_score,all_path]

end
end Erdos1189.Register
