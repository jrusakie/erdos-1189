import Erdos1189.DaAnswer
import Erdos1189.HullBox

namespace Erdos1189.Shell
open Finset Filter Topology Grid Transport Direct Split Erdos1189.Dense
open scoped Classical
noncomputable section

variable {k x n m T u : ℕ} {R D A : Mask}

/-! Take consecutive heights and skip an undersized pool before the
first query. Fuel is only a stopping bound. Neither tests nor costs
receive the minimum as a parameter. -/

def askAt (k x : ℕ) := if k ≤ (Hull.stockAt x).card then Hull.read k x else none

def walk (k : ℕ) : ℕ → ℕ → Option Mask
  | 0,_ => none
  | n+1,x =>
    match askAt k x with
    | none => walk k n (x+1)
    | some A => some A

def pay (bill : ℕ → ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x =>
    (if k ≤ (Hull.stockAt x).card then bill k x else 0) +
      match askAt k x with
      | none => pay bill k n (x+1)
      | some _ => 0

def solve (k : ℕ) := if 5 ≤ k then walk k (3 * 2^(k-3)) 1 else none
def expense (bill : ℕ → ℕ → ℕ) (k : ℕ) :=
  if 5 ≤ k then pay bill k (3 * 2^(k-3)) 1 else 0

theorem sufficient (z : m ∈ largestModulus k) (v : m ≤ x) : askAt k x ≠ none := by
  obtain ⟨B,h,_⟩ := Hull.lower z v
  obtain ⟨A,t,c,w⟩ := z
  have cap : k ≤ (Hull.stockAt x).card := c.ge.trans
    (card_le_card (Hull.covers t fun _ i => (w.2 i).trans v))
  rw [askAt,ite_eq_left cap,Hull.read,dite_eq_left (show (Hull.box k x).Nonempty from ⟨B,h⟩)]
  exact Option.some_ne_none _

theorem step_ok (z : askAt k x = some A) :
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ height A ≤ x ∧
      IsLeast (largestModulus k) (height A) := by
  unfold askAt at z
  split at z
  · exact Hull.read_ok z
  · contradiction

theorem walk_ok (h : IsLeast (largestModulus k) m) (q : x ≤ m) (p : m < x+n) :
    ∃ A, walk k n x = some A ∧ IsIrreducibleCoveringSet A ∧ A.card = k ∧ height A = m := by
  induction n generalizing x with
  | zero =>
    omega
  | succ n ih =>
    rw [walk]
    split
    next t =>
      have lt : x < m := lt_of_not_ge (fun e => sufficient h.1 e t)
      exact ih lt (by omega)
    next A t =>
      obtain ⟨ha,c,_,l⟩ := step_ok t
      exact ⟨_,rfl,ha,c,l.unique h⟩

theorem returns (h : 5 ≤ k) :
    ∃ A, solve k = some A ∧ IsIrreducibleCoveringSet A ∧ A.card = k ∧
      IsLeast (largestModulus k) (height A) ∧ height A = (erdos_1189.parts.ii.answer k).1 := by
  have a := answer_least h
  have z := (sharp_maximum k h).2 a.1
  obtain ⟨A,b,t,c,y⟩ := walk_ok a (show 1 ≤ _ from le_trans (by omega) (size_lower a.1))
    (show _ < 1+3*2^(k-3) by omega)
  rw [solve,ite_eq_left h]
  exact ⟨_,b,t,c,y.symm ▸ a,y⟩

theorem pay_le (bill : ℕ → ℕ → ℕ) (h : m ∈ largestModulus k) (q : x ≤ m)
    (b : ∀ j ≤ m, k ≤ (Hull.stockAt j).card → bill k j * u ≤ T) :
    pay bill k n x * u ≤ (m+1-x)*T := by
  induction n generalizing x with
  | zero => simp [pay]
  | succ n ih =>
    rw [pay,add_mul,show m+1-x = (m-x)+1 by omega,Nat.succ_mul,add_comm _ T]
    apply Nat.add_le_add
    · split
      · exact b _ q (by assumption)
      · simp
    split
    next t =>
      have lt : x < m := lt_of_not_ge (fun e => sufficient h e t)
      simpa only [Nat.succ_sub_succ_eq_sub] using ih lt
    · simp

theorem expense_le (bill : ℕ → ℕ → ℕ) (a : 5 ≤ k)
    (b : ∀ j ≤ (erdos_1189.parts.ii.answer k).1, k ≤ (Hull.stockAt j).card → bill k j * u ≤ T) :
    expense bill k * u ≤ (erdos_1189.parts.ii.answer k).1 * T := by
  have h := (answer_least a).1
  rw [expense,ite_eq_left a]
  exact pay_le bill h (le_trans (by omega) (size_lower h)) b

end
end Erdos1189.Shell
