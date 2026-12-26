import Erdos1189.LinearChoice
/-! A matching and rank rule with no enumeration of residue assignments. -/
namespace Erdos1189.Span
open Finset
variable {Z : Type} {a : Z → ℕ → ℚ} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {x y w : Chain ℚ Z}
variable {P Q L : Col} {F : List Col}

open Grid Transport

def survey (F : List Col) (k : ℕ) : ℕ → Mask → Mask → Collection
  | 0,_,_ => ∅
  | n+1,R,D =>
    match query F k D with
    | none => ∅
    | some G =>
      if G.card = k then {G}
      else Direct.best ((Split.zones k G R D).biUnion fun B => survey F k n B.1 B.2)

theorem survey_eq (v : ∀ i ∈ U, 1 < i) (R : Mask) (s : S ⊆ U) :
    survey (Phase.master U k) k n R S = Split.survey k n R S := by
  induction n generalizing R S with
  | zero => rfl
  | succ n ih =>
    rw [survey,Split.survey,query_eq v s]
    cases Grid.Stream.query k S
    · rfl
    · simp only
      split
      · rfl
      congr 1
      exact biUnion_congr rfl fun B b => ih _ ((Split.zone_inside b).trans s)

attribute [local irreducible] survey Split.survey

@[irreducible] def probe (k x : ℕ) :=
  let Z := survey (Phase.master (pool x) k) k ((pool x).card+1) ∅ (pool x)
  if h : Z.Nonempty then some (readOne Z h) else none

theorem probe_eq (k x : ℕ) : probe k x = Split.readBox k x := by
  simp only [probe,Split.readBox,Split.boxAt,survey_eq (Direct.pool_labels x) _ Subset.rfl]

def expand (k : ℕ) : ℕ → ℕ → Option Mask
  | 0,x => probe k x
  | n+1,x =>
    match probe k x with
    | none => expand k n (2*x)
    | some A => some A

theorem expand_eq (k n x : ℕ) : expand k n x = Split.expand k n x := by
  induction n generalizing x with
  | zero => exact probe_eq _ _
  | succ n ih =>
    rw [expand,Split.expand,probe_eq]
    cases Split.readBox k x
    · exact ih _
    · rfl

def solve (k : ℕ) := if 5 ≤ k then expand k k (k+1) else none

theorem solve_eq (k : ℕ) : solve k = Split.solve k := by
  simp only [solve,Split.solve,expand_eq]

theorem returns (h : 5 ≤ k) :
    ∃ S, solve k = some S ∧ IsIrreducibleCoveringSet S ∧ S.card = k ∧
      IsLeast (largestModulus k) (Direct.height S) ∧
        Direct.height S = (erdos_1189.parts.ii.answer k).1 := by
  rw [solve_eq]
  exact Split.returns h

end Erdos1189.Span
