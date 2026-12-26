import Erdos1189.Counts
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Linear combinations of products

A column with coefficient c and entries u(m) represents the function
A ↦ c ∏ m ∈ A, u(m). All the column operations are defined without A.
A single univariate coefficient extracts the desired homogeneous layer.
-/

noncomputable section
open Finset Polynomial
namespace Erdos1189

structure Columns where
  I : Type
  index : Fintype I
  coeff : I → ℤ
  weight : I → ℕ → ℤ

attribute [instance] Columns.index

namespace Columns

def value (F : Columns) (A : Finset ℕ) :=
  ∑ i : F.I, F.coeff i * ∏ m ∈ A, F.weight i m

def const (c : ℤ) : Columns where
  I := Unit
  index := inferInstance
  coeff _ := c
  weight _ _ := 1

def add (F G : Columns) : Columns where
  I := F.I ⊕ G.I
  index := inferInstance
  coeff := Sum.elim F.coeff G.coeff
  weight := Sum.elim F.weight G.weight

def times (F G : Columns) : Columns where
  I := F.I × G.I
  index := inferInstance
  coeff i := F.coeff i.1 * G.coeff i.2
  weight i m := F.weight i.1 m * G.weight i.2 m

def sub (F G : Columns) := F.add ((const (-1)).times G)

def vanish (F : Columns) : ℕ → Columns
  | 0 => const 1
  | n + 1 => ((const (n + 1)).sub F).times (F.vanish n)

def extract (F : Columns) (D : Finset ℕ) (k : ℕ) : ℤ :=
  if k ≤ D.card then
    ∑ i : F.I, F.coeff i *
      (∏ m ∈ D, (X + C (F.weight i m))).coeff (D.card - k)
  else 0

variable (F G : Columns) (A : Finset ℕ)

@[simp] theorem value_const (c : ℤ) : (const c).value A = c := by
  change (∑ _ : Unit, c * ∏ _m ∈ A, (1 : ℤ)) = c
  simp

@[simp] theorem value_add : (F.add G).value A = F.value A + G.value A := by
  change (∑ i : F.I ⊕ G.I, Sum.elim F.coeff G.coeff i *
    ∏ m ∈ A, Sum.elim F.weight G.weight i m) = _
  rw [Fintype.sum_sum_type]
  rfl

@[simp] theorem value_times : (F.times G).value A = F.value A * G.value A := by
  change (∑ i : F.I × G.I, F.coeff i.1 * G.coeff i.2 *
    ∏ m ∈ A, F.weight i.1 m * G.weight i.2 m) = _
  rw [Fintype.sum_prod_type, value, value, sum_mul]
  simp only [prod_mul_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

@[simp] theorem value_sub : (F.sub G).value A = F.value A - G.value A := by
  simp [sub, sub_eq_add_neg]

theorem value_vanish (n : ℕ) :
    (F.vanish n).value A = ∏ j ∈ range n, ((j : ℤ) + 1 - F.value A) := by
  induction n with
  | zero => simp [vanish]
  | succ n ih => rw [vanish, value_times, value_sub, value_const, ih, prod_range_succ_comm]

theorem zero_test (B : ℕ) (h0 : 0 ≤ F.value A) (hB : F.value A ≤ B) :
    (F.vanish B).value A = if F.value A = 0 then (B.factorial : ℤ) else 0 := by
  rw [value_vanish]
  split
  next h =>
    rw [Nat.factorial_eq_prod_range_add_one]
    simp only [h, sub_zero, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  next h =>
    exact prod_eq_zero (i := (F.value A - 1).toNat) (mem_range.mpr (by omega)) (by omega)

theorem extract_eq (D : Finset ℕ) (k : ℕ) :
    F.extract D k = ∑ A ∈ D.powersetCard k, F.value A := by
  unfold extract value
  split
  next h =>
    simp_rw [Finset.prod_X_add_C_coeff _ _ (Nat.sub_le D.card k),
      Nat.sub_sub_self h, mul_sum]
    rw [sum_comm]
  next h =>
    have he : D.powersetCard k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A ha
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp ha
      exact h (hc ▸ card_le_card hs)
    rw [he, sum_empty]

end Columns
end Erdos1189
