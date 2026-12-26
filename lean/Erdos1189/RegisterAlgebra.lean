import Erdos1189.RegisterProject
namespace Erdos1189.Register
open Finset Matrix
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]

/-! Pointwise algebra. Addition costs the sum of widths, multiplication
costs their product. -/

variable (M N : Machine K α)

def reletter (g : ℕ → β → α) : Machine K β where
  state := M.state
  first := M.first
  turn i a := M.turn i (g i a)
  last := M.last

theorem reletter_score (g : ℕ → β → α) (a : ℕ → β) (u : List ℕ) :
    score (reletter M g) u a = score M u (fun i => g i (a i)) := by
  have v : read (reletter M g) a u = read M (fun i => g i (a i)) u := by
    induction u with
    | nil => rfl
    | cons i u ih => rw [read,read,ih]; rfl
  rw [score,score,v]
  rfl

def zero (K α : Type) [Field K] : Machine K α where
  state := Empty
  first := 0
  turn _ _ := 0
  last := 0

def minus : Machine K α where
  state := M.state
  first := -M.first
  turn := M.turn
  last := M.last

theorem score_zero (a : ℕ → α) (u : List ℕ) :
    score (zero K α) u a = 0 := zero_dotProduct _

theorem minus_score (a : ℕ → α) (u : List ℕ) :
    score (minus M) u a = -score M u a := by
  have v : read (minus M) a u = read M a u := by
    induction u with
    | nil => rfl
    | cons i u ih => rw [read,read,ih]; rfl
  rw [score,score,v]
  exact neg_dotProduct _ _

theorem sum_dot {I J : Type} [Fintype I] [Fintype J] (a b : I → K) (c d : J → K) :
    (Sum.elim a c) ⬝ᵥ (Sum.elim b d) = a ⬝ᵥ b + c ⬝ᵥ d := by
  simp [dotProduct,Fintype.sum_sum_type]

theorem prod_dot {I J : Type} [Fintype I] [Fintype J] (a b : I → K) (c d : J → K) :
    (fun s : I × J => a s.1 * c s.2) ⬝ᵥ (fun s => b s.1 * d s.2) =
      (a ⬝ᵥ b) * (c ⬝ᵥ d) := by
  simp only [dotProduct,Fintype.sum_prod_type]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

def plus : Machine K α where
  state := M.state ⊕ N.state
  first := Sum.elim M.first N.first
  turn i a := Matrix.of (Sum.elim (fun j => Sum.elim (M.turn i a j) (fun _ => 0))
    (fun j => Sum.elim (fun _ => 0) (N.turn i a j)))
  last := Sum.elim M.last N.last

theorem plus_read (a : ℕ → α) (u : List ℕ) :
    read (plus M N) a u = Sum.elim (read M a u) (read N a u) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [read,ih,read,read]
    funext j
    cases j with
    | inl j =>
      have t := sum_dot (M.turn i (a i) j) (read M a u) (0 : N.state → K) (read N a u)
      rw [zero_dotProduct,add_zero] at t
      exact t
    | inr j =>
      have t := sum_dot (0 : M.state → K) (read M a u) (N.turn i (a i) j) (read N a u)
      rw [zero_dotProduct,zero_add] at t
      exact t

theorem plus_score (a : ℕ → α) (u : List ℕ) :
    score (plus M N) u a = score M u a + score N u a := by
  rw [score,score,score,plus_read]
  exact sum_dot M.first _ N.first _

def times : Machine K α where
  state := M.state × N.state
  first s := M.first s.1 * N.first s.2
  turn i a := Matrix.of (fun s t => M.turn i a s.1 t.1 * N.turn i a s.2 t.2)
  last s := M.last s.1 * N.last s.2

theorem times_read (a : ℕ → α) (u : List ℕ) :
    read (times M N) a u = fun j => read M a u j.1 * read N a u j.2 := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [read,ih,read,read]
    funext j
    exact prod_dot (M.turn i (a i) j.1) (read M a u) (N.turn i (a i) j.2) (read N a u)

theorem times_score (a : ℕ → α) (u : List ℕ) :
    score (times M N) u a = score M u a * score N u a := by
  rw [score,score,score,times_read]
  exact prod_dot M.first (read M a u) N.first (read N a u)

theorem widths : width (plus M N) = width M + width N ∧ width (times M N) = width M * width N :=
  ⟨Fintype.card_sum,Fintype.card_prod _ _⟩

end
end Erdos1189.Register
