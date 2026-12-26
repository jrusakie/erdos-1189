import Erdos1189.TapeThreshold
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace Erdos1189.Register
open Finset Matrix
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]

/-! Weighted finite state programs and local matrix certificates of
a zero function. The sites are distinct, with arbitrary finite alphabets. -/

structure Machine (K α : Type) [Field K] where
  state : Type
  [size : Fintype state]
  first : state → K
  turn : ℕ → α → Matrix state state K
  last : state → K

attribute [instance] Machine.size

variable (M : Machine K α)

def width := Fintype.card M.state

def read (a : ℕ → α) : List ℕ → M.state → K
  | [] => M.last
  | i::u => M.turn i (a i) *ᵥ read a u

def score (u : List ℕ) (a : ℕ → α) := M.first ⬝ᵥ read M a u

theorem read_ext {a b : ℕ → α} (e : ∀ i ∈ u, a i = b i) : read M a u = read M b u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [read,read,e i List.mem_cons_self,ih (fun j m => e j (List.mem_cons_of_mem _ m))]

theorem score_ext {a b : ℕ → α} (e : ∀ i ∈ u, a i = b i) : score M u a = score M u b := by
  rw [score,score,read_ext M e]

def accepts (d : ℕ → Finset α) (u : List ℕ) (a : ℕ → α) :=
  ∀ i ∈ u, a i ∈ d i

def zeroTest (d : ℕ → Finset α) (u : List ℕ) :=
  ∀ a, accepts d u a → score M u a = 0

def stable (d : ℕ → Finset α) (C : List ℕ → Matrix M.state M.state K) : List ℕ → Prop
  | [] => C [] *ᵥ M.last = M.last
  | i::u => stable d C u ∧ ∀ t ∈ d i, C (i::u) * (M.turn i t * C u) = M.turn i t * C u

def checks (d : ℕ → Finset α) (C : List ℕ → Matrix M.state M.state K) (u : List ℕ) :=
  stable M d C u ∧ M.first ᵥ* C u = 0

variable {M} {d : ℕ → Finset α} {C : List ℕ → Matrix M.state M.state K}

theorem contains (h : stable M d C u) {a : ℕ → α} (v : accepts d u a) :
    C u *ᵥ read M a u = read M a u := by
  induction u with
  | nil => exact h
  | cons i u ih =>
    rw [stable] at h
    have e := ih h.1 (fun j m => v j (List.mem_cons_of_mem _ m))
    have y := congrArg (fun A : Matrix M.state M.state K => A *ᵥ read M a u)
      (h.2 _ (v _ List.mem_cons_self))
    simp only [← mulVec_mulVec,e] at y
    exact y

theorem sound (h : checks M d C u) : zeroTest M d u := by
  intro a v
  rw [score,← contains h.1 v,dotProduct_mulVec,h.2,zero_dotProduct]

end
end Erdos1189.Register
