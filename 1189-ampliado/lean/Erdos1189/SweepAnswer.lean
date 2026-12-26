import Erdos1189.SweepRead
/-! Stop at the first successful height, carrying pivots from one height to the next. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

open Transport Transport.Direct

def advance (k r : ℕ) : ℕ → ℕ → State (FieldAt k) → Option Mask
  | 0,_,s => takeBest k s.1
  | n+1,x,s =>
    match takeBest k s.1 with
    | some A => some A
    | none => advance k r n (x+1) (scan r s (incoming k r x))

def attempt (k r limit : ℕ) : Option Mask :=
  advance k r limit 0 (scan r (start (FieldAt k)) (initialRows k r))

def solve (k : ℕ) := if 5 ≤ k then attempt k (k+1) (3 * 2^(k-3)) else none

theorem advance_ok (k n x : ℕ)
    (w : ∀ i ∈ largestModulus k, x ≤ i)
    (g : ∃ i ∈ largestModulus k, i ≤ x+n) :
    ∃ S, advance k (k+1) n x (throughHeight k (k+1) x) = some S ∧ optimal k S ∧
      takeBest k (throughHeight k (k+1) (height S)).1 = some S := by
  induction n generalizing x with
  | zero =>
    rw [advance]
    cases h : takeBest k (throughHeight k (k+1) x).1 with
    | none =>
      obtain ⟨i,m,l⟩ := g
      have := read_none (all_emissions k x) h m
      omega
    | some S =>
      obtain ⟨z,t⟩ := read_least (all_emissions k x) h
      exact ⟨S,rfl,z,by rwa [le_antisymm t (w _ z.2.2.1)]⟩
  | succ n ih =>
    rw [advance]
    cases h : takeBest k (throughHeight k (k+1) x).1 with
    | none =>
      rw [←throughHeight_next]
      exact ih (x+1) (fun _ m => read_none (all_emissions k x) h m)
        (by rwa [show x+1+n = x+n.succ by omega])
    | some S =>
      obtain ⟨z,t⟩ := read_least (all_emissions k x) h
      exact ⟨S,rfl,z,by rwa [le_antisymm t (w _ z.2.2.1)]⟩

theorem exact_at (h : 5 ≤ k) :
    ∃ S, solve k = some S ∧ optimal k S ∧
      takeBest k (throughHeight k (k+1) (height S)).1 = some S ∧
      ∀ y < height S, takeBest k (throughHeight k (k+1) y).1 = none := by
  obtain ⟨S,q,j,v⟩ := advance_ok k (3 * 2^(k-3)) 0 (fun _ _ => Nat.zero_le _)
    ⟨_,(sharp_maximum k h).1,by simp⟩
  refine ⟨S,by rw [solve,ite_eq_left h]; exact q,j,v,fun y z => ?_⟩
  cases t : takeBest k (throughHeight k (k+1) y).1 with
  | none => rfl
  | some A =>
    obtain ⟨a,b⟩ := read_least (all_emissions k y) t
    exact (not_le_of_gt z ((j.2.2.2 a.2.2.1).trans b)).elim

theorem returns (h : 5 ≤ k) :
    ∃ S, solve k = some S ∧ IsIrreducibleCoveringSet S ∧ S.card = k ∧
      IsLeast (largestModulus k) (height S) ∧ height S = (erdos_1189.parts.ii.answer k).1 := by
  obtain ⟨S,q,⟨a,b,c⟩,_⟩ := exact_at h
  exact ⟨S,q,a,b,c,c.unique (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1⟩

end Erdos1189.Sweep
