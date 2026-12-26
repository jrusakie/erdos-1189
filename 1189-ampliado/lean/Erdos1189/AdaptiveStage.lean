import Erdos1189.AdaptiveDrive
namespace Erdos1189.Adaptive
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

/-! Increasing the stock never invalidates a round. This gives one
cumulative count through all heights and all degrees. -/

variable [DecidableEq R] {f : Solver R} {s : Data R} {y : ℕ}

theorem enlargement (v : ∀ i ∈ D, 1 < i) (a : U ⊆ D) (d : guard U k r s) :
    guard D k r s := by
  refine ⟨?_,d.2⟩
  intro T m
  obtain ⟨p,g,h⟩ := d.1 T m
  refine ⟨p.trans a,g,fun c q l => ?_⟩
  exact h c ⟨(old_iff a v).mpr ⟨q.1,l.trans p⟩,by simp,q.2.2⟩ l

theorem positive_of (d : guard U k r s) (h : ∀ T ∈ s.1, IsCoveringSet T) :
    positive U k s.1 := by
  refine ⟨fun T m => ?_,d.2.2⟩
  obtain ⟨l,c,_⟩ := d.1 T (membership.mpr (.inl m))
  exact ⟨l,c,h T m⟩

abbrev Engine (k : ℕ) := Solver (FieldAt k)

def legitimate (k r : ℕ) (f : Engine k) :=
  ∀ x, solves (stock k x) k r f

theorem legitimate_byRows (k r : ℕ) :
    legitimate k r (byRows (FieldAt k) k r) := by
  intro x
  let R := FieldAt k
  let _ : NeZero (period (stock k x) : R) := ⟨permitted k x⟩
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure R) (period (stock k x))
  exact byRows_ok η (proper k x) (algebraMap R _) _ _

def stage (k r : ℕ) (f : Engine k) : ℕ → ℕ × Data (FieldAt k)
  | 0 => run (stock k 0) k r f (emptyData _)
  | x+1 =>
    let z := stage k r f x
    let y := run (stock k (x+1)) k r f z.2
    (z.1+y.1, y.2)

variable {E : Engine k}

theorem stages (j : legitimate k r E) (x : ℕ) :
    successful (stock k x) k r (emptyData _) (stage k r E x) := by
  induction x with
  | zero => exact run_ok (proper _ _) (j _) (guard_empty ..)
  | succ x ih =>
    obtain ⟨d,c,b,m⟩ := run_ok (proper _ _) (j (x+1))
      (enlargement (proper _ _) (growth k (Nat.le_succ x)) ih.1)
    rw [stage]
    refine ⟨d,c,?_,ih.2.2.2.trans m⟩
    dsimp only
    rw [←add_assoc,ih.2.2.1,b]

theorem total (j : legitimate k r E) (x : ℕ) :
    (stage k r E x).1 = (held (stage k r E x).2).card := by
  have t := (stages j x).2.2.1
  rwa [held_empty,card_empty,zero_add] at t

theorem exact_when (j : legitimate k r E) :
    reports (stock k x) k (stage k r E x).2.1 ↔
      ∀ T ∈ (stage k r E x).2.1, IsCoveringSet T := by
  refine ⟨fun a T m => ((a T).mp m).2.2.1,fun v => ?_⟩
  obtain ⟨d,c,_⟩ := stages j x
  exact certify (r:=r) ⟨positive_of d v,c⟩

theorem exact (j : legitimate k (k+1) E) (x : ℕ) :
    reports (stock k x) k (stage k (k+1) E x).2.1 :=
  (exact_when j).mpr (fun T m => (stages j x).1.2.1 T m rfl)

end Erdos1189.Adaptive
