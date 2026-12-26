import Erdos1189.RegisterSum
namespace Erdos1189.Register
open Finset Matrix
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]

/-! Completeness never requires a bound on the width of a guessed
factorization. A sparse table has a direct diagonal realization. -/

variable {I : Type} (T : Finset I) (f : I → ℕ → α) (y : I → K)

def table : Machine K α where
  state := ↥T
  first t := y t.val
  turn i a := Matrix.of (fun t v => if t = v ∧ a = f t.val i then 1 else 0)
  last _ := 1

theorem table_read (u : List ℕ) (a : ℕ → α) (t : ↥T) :
    read (table T f y) a u t = if ∀ i ∈ u, a i = f t.val i then 1 else 0 := by
  induction u with
  | nil => simp [read,table]
  | cons i u ih =>
    rw [read]
    change (∑ j : ↥T, (if t = j ∧ a i = f t.val i then (1:K) else 0) *
      read (table T f y) a u j) = _
    rw [sum_eq_single t]
    · rw [ih]
      by_cases m : a i = f t.val i <;> simp [m]
    · intro j _ h
      rw [ite_eq_right (fun g => h g.1.symm),zero_mul]
    simp

theorem table_score (u : List ℕ) (j : I) (m : j ∈ T)
    (h : ∀ l ∈ T, (∀ i ∈ u, f j i = f l i) → j = l) :
    score (table T f y) u (f j) = y j := by
  change (∑ t : ↥T, y t.val * read (table T f y) (f j) u t) = _
  rw [sum_eq_single (⟨j,m⟩ : ↥T)]
  · rw [table_read]
    simp
  · intro l _ n
    have e : ¬ ∀ i ∈ u, f j i = f l.val i :=
      fun g => n (Subtype.ext (h _ l.property g).symm)
    rw [table_read,ite_eq_right e,mul_zero]
  simp

theorem table_width : width (table T f y) = T.card := Fintype.card_coe _

end
end Erdos1189.Register
