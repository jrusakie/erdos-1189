import Erdos1189.JdTravel
import Erdos1189.IeAnswer

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

namespace Pruned
open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

abbrev Summary := Record × ℕ

def runAt (f : Probe) (k x : ℕ) : Summary :=
  let U := Hull.stockAt x
  if k ≤ U.card ∧ x ∈ U then
    let p := gather2 (starts k x U) fun B => travel f k (U.card+1) B.1 B.2
    ((Gb.select p.1.1,1 + 2^(front k U).card + p.1.2),p.2)
  else ((none,1),0)

def go (f : Probe) (k : ℕ) : ℕ → ℕ → Summary
  | 0,_ => ((none,0),0)
  | n+1,x =>
    let a := runAt f k x
    match a.1.1 with
    | none =>
      let r := go f k n (x+1)
      ((r.1.1,a.1.2+r.1.2),a.2+r.2)
    | some A => ((some A,a.1.2),a.2)

def search (k : ℕ) : Summary :=
  if 5 ≤ k then go Rapid.test k (3 * 2^(k-3)) 1 else ((none,0),0)

def minimum (k : ℕ) := (search k).1.1.map height

attribute [local irreducible] gather visit gather2 travel Gb.select trial runAt climb go

theorem run_le (t : FixedTest f) (l : 5 ≤ k) :
    (runAt f k x).1.1 = (trial f k x).1 ∧ (runAt f k x).1.2 ≤ (trial f k x).2 := by
  simp only [runAt,trial]
  split
  · let U := Hull.stockAt x
    have e := gather2_le (go:=fun B => travel f k (U.card+1) B.1 B.2)
      (pre:=fun B => visit f k (U.card+1) B.1 B.2) (Subset.refl (starts k x U))
      (fun _ m _ _ => m) (fun _ m =>
        travel_le t l (fun _ i => Hull.valid _ _ ((start_sub m).2 i)) (start_good m))
    exact ⟨congrArg Gb.select e.1,Nat.add_le_add_left e.2 _⟩
  · exact ⟨rfl,le_rfl⟩

theorem go_le (t : FixedTest f) (l : 5 ≤ k) :
    (go f k n x).1.1 = (climb f k n x).1 ∧ (go f k n x).1.2 ≤ (climb f k n x).2 := by
  induction n generalizing x with
  | zero => simp [go,climb]
  | succ n ih =>
    obtain ⟨a,b⟩ := run_le (x:=x) t l
    rw [go,climb]
    dsimp only
    rw [a]
    cases (trial f k x).1
    · exact ⟨(ih (x:=x+1)).1,Nat.add_le_add b (ih (x:=x+1)).2⟩
    · exact ⟨rfl,b⟩

theorem search_le (k : ℕ) :
    (search k).1.1 = (Sieved.search k).1 ∧ (search k).1.2 ≤ (Sieved.search k).2 := by
  rw [search,Sieved.search,Rapid.test_eq]
  split
  next h => exact go_le Gc.test_ok h
  · exact ⟨rfl,le_rfl⟩

end Pruned

end Erdos1189.Sieved
