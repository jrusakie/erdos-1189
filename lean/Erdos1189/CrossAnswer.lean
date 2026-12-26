import Erdos1189.CrossFit
namespace Erdos1189.Cross
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
variable {A₀ B F V W : Raw R} {φ : R →+* K} {z : R}
variable [DecidableEq R] {G : Frame R} {J : Finset Index}

/-! Unconditional answers at full depth. At a smaller depth a placement
for each reported set suffices to validate the entire output. -/

open Transport Transport.Direct

def engine (k r : ℕ) := dual (FieldAt k) k r

def logAt (k r x : ℕ) := stage k r (engine k r) x

def solve (k : ℕ) := Adaptive.answer k (engine k (k+1))

theorem works (k r : ℕ) : legitimate k r (engine k r) := by
  intro x
  let R := FieldAt k
  let _ : NeZero (period (stock k x) : R) := ⟨permitted k x⟩
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure R) (period (stock k x))
  exact solves_dual η (proper k x) (algebraMap R _) _ _

theorem rounds (k r x : ℕ) :
    (logAt k r x).1 = (held (logAt k r x).2).card := total (works k r) x

theorem agrees (k r x : ℕ) :
    reports (stock k x) k (logAt k r x).2.1 ↔
      ∀ S ∈ (logAt k r x).2.1, IsCoveringSet S := exact_when (works k r)

theorem sparse (k r x : ℕ) :
    confirms k r (stock k x) (logAt k r x).2.1 (weight (logAt k r x).2.2) :=
  (stages (works k r) x).2.1

theorem full (k x : ℕ) :
    reports (stock k x) k (logAt k (k+1) x).2.1 := Adaptive.exact (works k (k+1)) _

theorem threshold (k x : ℕ) :
    IsLeast (largestModulus k) x ↔
      ∃ r ≤ k+1, caseFile k x r (logAt k r x).2.1 (weight (logAt k r x).2.2) := by
  constructor
  · intro l
    have q := full k x
    obtain ⟨A,m,_⟩ := mem_image.mp ((spectrum q le_rfl).mpr ⟨l.1,le_rfl⟩)
    refine ⟨k+1,le_rfl,⟨true_positive q,sparse k (k+1) x⟩,⟨A,m⟩,fun S t => ?_⟩
    obtain ⟨v,h⟩ := (spectrum q le_rfl).mp (mem_image_of_mem height t)
    exact le_antisymm h (l.2 v)
  rintro ⟨_,_,p⟩
  exact (Sweep.single p).2

theorem exact_at (h : 5 ≤ k) :
    ∃ S, solve k = some S ∧ optimal k S ∧
      takeBest k (logAt k (k+1) (height S)).2.1 = some S ∧
      ∀ y < height S, takeBest k (logAt k (k+1) y).2.1 = none :=
  optimum (works k (k+1)) h

theorem returns (h : 5 ≤ k) :
    ∃ S, solve k = some S ∧ IsIrreducibleCoveringSet S ∧ S.card = k ∧
      IsLeast (largestModulus k) (height S) ∧ height S = (erdos_1189.parts.ii.answer k).1 := by
  obtain ⟨S,q,⟨a,b,c⟩,_⟩ := exact_at h
  exact ⟨S,q,a,b,c,c.unique (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1⟩

end Erdos1189.Cross
