import Erdos1189.RegisterAlgebra
namespace Erdos1189.Hankel
open Finset Matrix Erdos1189.Register
noncomputable section
open scoped Classical
variable {K α : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Each alphabet is finite, and can even be empty. Store the
prefix in reverse order so that adding one letter needs no cast. -/

def Letters (d : ℕ → Finset α) : List ℕ → Type
  | [] => Unit
  | i::u => ↥(d i) × Letters d u

def nil (d : ℕ → Finset α) : Letters d [] := ()

def join (t : ↥(d i)) (b : Letters d u) : Letters d (i::u) := (t,b)

@[instance_reducible] def entries (d : ℕ → Finset α) : (u : List ℕ) → Fintype (Letters d u)
  | [] => inferInstanceAs (Fintype Unit)
  | i::u =>
    letI := entries d u
    inferInstanceAs (Fintype (↥(d i) × Letters d u))

attribute [instance] entries

def volume (d : ℕ → Finset α) (u : List ℕ) := (u.map fun i => (d i).card).prod

theorem size (d : ℕ → Finset α) (u : List ℕ) :
    Fintype.card (Letters d u) = volume d u := by
  induction u with
  | nil => exact Fintype.card_unit
  | cons i u ih =>
    change Fintype.card (↥(d i) × Letters d u) = (d i).card * volume d u
    rw [Fintype.card_prod,Fintype.card_coe,ih]

def right (M : Machine K α) (d : ℕ → Finset α) :
    (u : List ℕ) → Letters d u → M.state → K
  | [],_ => M.last
  | i::u,b =>
    let c : ↥(d i) × Letters d u := b
    M.turn i c.1 *ᵥ right M d u c.2

def left (M : Machine K α) (d : ℕ → Finset α) :
    (p : List ℕ) → Letters d p → M.state → K
  | [],_ => M.first
  | i::p,b =>
    let c : ↥(d i) × Letters d p := b
    left M d p c.2 ᵥ* M.turn i c.1

def trace (M : Machine K α) (d : ℕ → Finset α) (p : List ℕ) :
    (M.state → K) →ₗ[K] (Letters d p → K) where
  toFun v a := left M d p a ⬝ᵥ v
  map_add' v w := by ext a; exact dotProduct_add ..
  map_smul' t v := by ext a; exact dotProduct_smul ..

def column (M : Machine K α) (d : ℕ → Finset α) (p u : List ℕ) (b : Letters d u) :=
  trace M d p (right M d u b)

theorem shift (M : Machine K α) (t : ↥(d i)) (c : Letters d p) (b : Letters d u) :
    column M d p (i::u) (join t b) c = column M d (i::p) u b (join t c) := by
  change _ ⬝ᵥ (M.turn i t *ᵥ right M d u b) = (left M d p c ᵥ* M.turn i t) ⬝ᵥ _
  exact dotProduct_mulVec ..

end
end Erdos1189.Hankel
