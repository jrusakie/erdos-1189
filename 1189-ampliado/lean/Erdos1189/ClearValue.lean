import Erdos1189.ClearPool
/-! An implementation rule with no list of preceding obstructions, no
memoized pool dictionary, no generators and no placement table. -/
namespace Erdos1189.Grid.Stream
open Finset Fusion
variable {A B P Q L R : Demand} {a b : Atom} {c : Price} {k x n K E i m : ℕ}
    {W H U V S D : Mask} {j : Cut} {f : Need}

open Transport

def bestNow (k : ℕ) (D : Mask) :=
  Direct.best (D.biUnion fun d => winner k (upto D d))

theorem bestNow_eq (k : ℕ) (D : Mask) : bestNow k D = Direct.optimum k D := by
  simp only [bestNow,winner_eq,Direct.optimum,Direct.options]

def query (k : ℕ) (D : Mask) :=
  if h : (bestNow k D).Nonempty then some (readOne (bestNow k D) h) else none

theorem query_eq (k : ℕ) (D : Mask) : query k D = Tiling.ask k D := by
  simp only [query,bestNow_eq,Tiling.ask]

def descent (k : ℕ) : ℕ → Mask → Mask → Collection
  | 0,_,_ => ∅
  | n+1,S,D =>
    match query k D with
    | none => ∅
    | some G =>
      if G.card = k then {G}
      else Direct.best ((Tiling.parts k G S D).biUnion fun B =>
        descent k n (S ∪ B) (Tiling.ceiling G D B))

theorem descent_eq (k n : ℕ) (S D : Mask) :
    descent k n S D = Tiling.visit k n S D := by
  induction n generalizing S D with
  | zero => rfl
  | succ n ih =>
    rw [descent,Tiling.visit,query_eq]
    cases Tiling.ask k D
    · rfl
    · simp only [ih]

attribute [local irreducible] descent Tiling.visit

@[irreducible] def box (k x : ℕ) :=
  let Z := descent k ((pool x).card+1) ∅ (pool x)
  if h : Z.Nonempty then some (readOne Z h) else none

theorem box_eq (k x : ℕ) : box k x = Tiling.valueIn k x := by
  simp only [box,Tiling.valueIn,Tiling.initialPool,descent_eq]

def expand (k : ℕ) : ℕ → ℕ → Option Mask
  | 0,x => box k x
  | n+1,x =>
    match box k x with
    | none => expand k n (2*x)
    | some A => some A

theorem expand_eq (k n x : ℕ) : expand k n x = Tiling.expandBox k n x := by
  induction n generalizing x with
  | zero => exact box_eq _ _
  | succ n ih =>
    rw [expand,Tiling.expandBox,box_eq]
    cases Tiling.valueIn k x
    · exact ih _
    · rfl

def solve (k : ℕ) := if 5 ≤ k then expand k k (k+1) else none

theorem solve_eq (k : ℕ) : solve k = Tiling.compute k := by
  simp only [solve,Tiling.compute,expand_eq]

theorem returns (h : 5 ≤ k) :
    ∃ S, solve k = some S ∧ IsIrreducibleCoveringSet S ∧ S.card = k ∧
      IsLeast (largestModulus k) (Direct.height S) ∧
        Direct.height S = (erdos_1189.parts.ii.answer k).1 := by
  rw [solve_eq]
  exact Tiling.compute_exact h

end Erdos1189.Grid.Stream
