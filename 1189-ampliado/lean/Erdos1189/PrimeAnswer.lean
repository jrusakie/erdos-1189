import Erdos1189.GoodPrime
import Erdos1189.DiagonalValue
/-! An all-degrees algorithm with one elimination per box over a small prime field. -/
namespace Erdos1189.Modular
open Finset Erdos1189.Span Erdos1189.Row Erdos1189.Phase
variable {R K : Type} [Field R] [Field K] {L k m i j n r d p : ℕ} {S T U D : Finset ℕ}
    {u : List ℕ} {b c e : Index} {ξ : K} {C : Col} {F : List Col}

open Grid Transport Transport.Direct
variable {x : ℕ}

def flags (R : Type) [Field R] [DecidableEq R] (U : Mask) (k : ℕ) :=
  let M := (diagonal U k).map (castUnit R)
  let G := pivots (M.length+1) M
  ((rows U k).filter (fun e => !(locate (Row.residual G [(e,1)])).isNone)).toFinset

theorem flags_eq (R : Type) [Field R] [DecidableEq R] (p : ∀ i ∈ U, 1 < i)
    (w : (period U : R) ≠ 0) : flags R U k = marked U k := by
  ext e
  unfold flags
  dsimp only
  rw [List.mem_toFinset,List.mem_filter,one_elimination (Nat.lt_succ_self _),
    Bool.not_eq_true',mem_marked p,←Row.mem_rows]
  exact and_congr_right (fun h => flag R p w h)

def choices (k x : ℕ) :=
  let F := (flags (ZMod (prime x)) (pool x) k).image Finsupp.support
  (F.filter fun S => ∀ T ∈ F, ¬T ⊂ S).filter fun S => S.card = k

theorem choices_eq (k x : ℕ) : choices k x = Row.layer k x k := by
  rw [choices,flags_eq _ (pool_labels x) (good x)]
  rfl

theorem box_iff : S ∈ choices k x ↔
    IsIrreducibleCoveringSet S ∧ S.card = k ∧ height S ≤ x := by
  rw [choices_eq,Row.layer_iff le_rfl]

def pick (k x : ℕ) :=
  let Z := firsts (choices k x)
  if l : Z.Nonempty then some (readOne Z l) else none

def solve (k : ℕ) := Row.via pick k

theorem solve_eq (k : ℕ) : solve k = Row.solve k := by
  have t : pick = Row.first := by
    funext j x
    unfold pick Row.first
    simp only [choices_eq]
  rw [solve,t,Row.solve]

theorem returns (h : 5 ≤ k) :
    ∃ S, solve k = some S ∧ IsIrreducibleCoveringSet S ∧ S.card = k ∧
      IsLeast (largestModulus k) (height S) ∧ height S = (erdos_1189.parts.ii.answer k).1 := by
  rw [solve_eq]
  exact Row.returns h

end Erdos1189.Modular
