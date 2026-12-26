import Erdos1189.GbDive

/-! A depth-first evaluator. Only the local node report is needed,
never a trace accumulated from a subtree or a list of intervals. -/
namespace Erdos1189.Fixed.Gb
open Finset Grid Transport Direct Split Tiling Shell


def explore (f : Probe) (k : ℕ) : ℕ → Mask → Mask → Collection
  | 0,_,_ => ∅
  | n+1,R,D =>
    match (node f k D).1 with
    | none => ∅
    | some G =>
      if G.card = k then {G}
      else dive k G (explore f k n) (D.card+1) R D

theorem explore_small (f : Probe) (k n : ℕ) (R D : Mask) :
    (explore f k n R D).card ≤ 1 := by
  cases n with
  | zero => simp [explore]
  | succ n =>
    rw [explore]
    split
    · simp
    split
    · simp
    exact dive_small ..

theorem explore_eq (f : Probe) (k n : ℕ) (R D : Mask) :
    explore f k n R D = (Fp.countedTree f k n R D).1.1 := by
  induction n generalizing R D with
  | zero => rfl
  | succ n ih =>
    rw [explore,Fp.countedTree]
    dsimp only
    cases (node f k D).1 with
    | none => rfl
    | some G => by_cases h : G.card = k <;> simp only [h,↓reduceIte,dive_eq,ih]

def select (F : Collection) : Option Mask :=
  if h : F.Nonempty then some (readOne F h) else none

def atHeight (f : Probe) (k x : ℕ) : Option Mask :=
  let U := Hull.stockAt x
  if k ≤ U.card ∧ (Hull.stockAt (x-1)).card < U.card then
    select (explore f k (U.card+1) ∅ U)
  else none

theorem atHeight_eq (f : Probe) (k x : ℕ) :
    atHeight f k x = (Fp.countedAttempt f k x).1.1 := by
  simp only [atHeight,Fp.countedAttempt]
  split
  · exact congrArg select (explore_eq f k ((Hull.stockAt x).card+1) ∅ (Hull.stockAt x))
  · rfl

def stream (f : Probe) (k : ℕ) : ℕ → ℕ → Option Mask
  | 0,_ => none
  | n+1,x =>
    match atHeight f k x with
    | none => stream f k n (x+1)
    | some A => some A

theorem stream_eq (f : Probe) (k n x : ℕ) :
    stream f k n x = (Fp.countedLoop f k n x).1.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [stream,Fp.countedLoop,atHeight_eq]
    dsimp only
    cases (Fp.countedAttempt f k x).1.1 with
    | none => exact ih (x+1)
    | some A => rfl

end Erdos1189.Fixed.Gb
