import Erdos1189.AdaptiveStage
namespace Erdos1189.Adaptive
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

/-! Stop at the first successful height, carrying forward the entire
sparse certificate. Any correct local implementation gives the same height. -/

open Transport Transport.Direct
variable {E : Engine k}

def follow (k r : ℕ) (f : Engine k) :
    ℕ → ℕ → (ℕ × Data (FieldAt k)) → Option Mask
  | 0,_,s => takeBest k s.2.1
  | n+1,x,s =>
    match takeBest k s.2.1 with
    | some A => some A
    | none =>
      let y := run (stock k (x+1)) k r f s.2
      follow k r f n (x+1) (s.1 + y.1, y.2)

def trial (k r : ℕ) (f : Engine k) (limit : ℕ) :=
  follow k r f limit 0 (stage k r f 0)

def answer (k : ℕ) (f : Engine k) :=
  if 5 ≤ k then trial k (k+1) f (3 * 2^(k-3)) else none

def solve (k : ℕ) := answer k (byRows (FieldAt k) k (k+1))

theorem follow_ok (j : legitimate k (k+1) E) (n x : ℕ)
    (w : ∀ i ∈ largestModulus k, x ≤ i)
    (g : ∃ i ∈ largestModulus k, i ≤ x+n) :
    ∃ S, follow k (k+1) E n x (stage k (k+1) E x) = some S ∧ optimal k S ∧
      takeBest k (stage k (k+1) E (height S)).2.1 = some S := by
  induction n generalizing x with
  | zero =>
    rw [follow]
    cases h : takeBest k (stage k (k+1) E x).2.1 with
    | none =>
      obtain ⟨i,m,l⟩ := g
      have := read_none (exact j x) h m
      omega
    | some S =>
      obtain ⟨z,t⟩ := read_least (exact j x) h
      exact ⟨S,rfl,z,by rwa [le_antisymm t (w _ z.2.2.1)]⟩
  | succ n ih =>
    rw [follow]
    cases h : takeBest k (stage k (k+1) E x).2.1 with
    | none =>
      exact ih (x+1) (fun _ m => read_none (exact j x) h m)
        (by rwa [show x+1+n = x+n.succ by omega])
    | some S =>
      obtain ⟨z,t⟩ := read_least (exact j x) h
      exact ⟨S,rfl,z,by rwa [le_antisymm t (w _ z.2.2.1)]⟩

theorem optimum (j : legitimate k (k+1) E) (h : 5 ≤ k) :
    ∃ S, answer k E = some S ∧ optimal k S ∧
      takeBest k (stage k (k+1) E (height S)).2.1 = some S ∧
      ∀ y < height S, takeBest k (stage k (k+1) E y).2.1 = none := by
  obtain ⟨S,q,j',v⟩ := follow_ok j (3 * 2^(k-3)) 0 (fun _ _ => Nat.zero_le _)
    ⟨_,(sharp_maximum k h).1,by simp⟩
  refine ⟨S,by rw [answer,ite_eq_left h]; exact q,j',v,fun y z => ?_⟩
  cases t : takeBest k (stage k (k+1) E y).2.1 with
  | none => rfl
  | some A =>
    obtain ⟨a,b⟩ := read_least (exact j y) t
    exact (not_le_of_gt z ((j'.2.2.2 a.2.2.1).trans b)).elim

theorem returns (h : 5 ≤ k) :
    ∃ S, solve k = some S ∧ IsIrreducibleCoveringSet S ∧ S.card = k ∧
      IsLeast (largestModulus k) (height S) ∧ height S = (erdos_1189.parts.ii.answer k).1 := by
  obtain ⟨S,q,⟨a,b,c⟩,_⟩ := optimum (legitimate_byRows k (k+1)) h
  exact ⟨S,q,a,b,c,c.unique (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1⟩

end Erdos1189.Adaptive
