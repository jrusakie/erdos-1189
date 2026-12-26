import Erdos1189.SweepVector
/-! An exact threshold from one antichain, positive witnesses and one sparse vector. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

open Transport Transport.Direct

def record (k x r : ℕ) (P : Collection) (w : Index → FieldAt k) :=
  positive (stock k x) k P ∧ confirms k r (stock k x) P w

def attainable (k x r : ℕ) (w : Index → FieldAt k) :=
  ∃ E : Finset Index, E.card ≤ (ledger (stock k x) k r).card ∧ ∀ b ∉ E, w b = 0

def caseFile (k x r : ℕ) (P : Collection) (w : Index → FieldAt k) :=
  record k x r P w ∧ (emitted P k).Nonempty ∧ (∀ A ∈ emitted P k, height A = x)

variable {w : Index → FieldAt k}

theorem certify (g : record k x r P w) : reports (stock k x) k P := by
  let R := FieldAt k
  let _ : NeZero (period (stock k x) : R) := ⟨permitted k x⟩
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure R) (period (stock k x))
  exact independent_check η (proper k x) (algebraMap R _) g.2 g.1

theorem single (c : caseFile k x r P w) :
    (∃ S ∈ P, IsIrreducibleCoveringSet S ∧ S.card = k ∧ height S = x) ∧
    IsLeast (largestModulus k) x := by
  obtain ⟨g,⟨A,m⟩,t⟩ := c
  have v := certify g
  obtain ⟨a,b,_⟩ := (degrees v le_rfl).mp m
  have h := t A m
  refine ⟨⟨A,(mem_filter.mp m).1,a,b,h⟩,⟨A,a,b,?_⟩,fun i y => ?_⟩
  · rw [←h]
    exact at_height a.1.nonempty
  by_contra! p
  obtain ⟨S,j,rfl⟩ := mem_image.mp ((spectrum v le_rfl).mpr ⟨y,p.le⟩)
  exact p.ne (t S j)

theorem one_vector (k x : ℕ) (P : Collection) :
    reports (stock k x) k P ↔
      ∃ r ≤ k+1, ∃ w, attainable k x r w ∧ record k x r P w := by
  constructor
  · intro j
    have e : P = (throughHeight k (k+1) x).1 := by
      ext S
      rw [j,all_emissions k x]
    refine ⟨k+1,le_rfl,weights (throughHeight k (k+1) x).2,
      ⟨_,sparse k (k+1) x,fun _ => inactive⟩,true_positive j,?_⟩
    rw [e]
    exact delivered k (k+1) x
  rintro ⟨_,_,_,_,c⟩
  exact certify c

theorem exact_threshold (k x : ℕ) :
    IsLeast (largestModulus k) x ↔
      ∃ r ≤ k+1, ∃ P w, attainable k x r w ∧ caseFile k x r P w := by
  constructor
  · intro l
    have g := all_emissions k x
    obtain ⟨r,h,w,t,a⟩ := (one_vector k x _).mp g
    obtain ⟨S,m,_⟩ := mem_image.mp ((spectrum g le_rfl).mpr ⟨l.1,le_rfl⟩)
    refine ⟨r,h,_,w,t,a,⟨S,m⟩,fun B j => ?_⟩
    obtain ⟨v,q⟩ := (spectrum g le_rfl).mp (mem_image_of_mem height j)
    exact le_antisymm q (l.2 v)
  rintro ⟨_,_,_,_,_,c⟩
  exact (single c).2

end Erdos1189.Sweep
