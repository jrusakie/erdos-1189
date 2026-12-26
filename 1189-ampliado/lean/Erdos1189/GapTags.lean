import Erdos1189.GapFace
import Mathlib.Data.Nat.Pairing
namespace Erdos1189.RankGap
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open scoped Classical
variable {F G : List Col} {E : List Mask} {f : Mask → Col} {Q : Mask → Prop}

/-! A direct sum of copies of a matrix. The name of a copy is
stored in the row index, using a reversible pairing. -/

def replace (b : Index) (n : ℕ) : Index :=
  ⟨if n = 0 then b.support.erase 0 else insert 0 b.support, fun i => if i = 0 then n else b i,
    by
      intro i
      by_cases h : i = 0 <;> by_cases q : n = 0 <;> simp [h,q,Finsupp.mem_support_iff]⟩

def stamp (i : ℕ) (b : Index) := replace b (Nat.pair i (b 0))
def digit (e : Index) := (Nat.unpair (e 0)).1
def forget (e : Index) := replace e (Nat.unpair (e 0)).2

theorem digit_stamp (i : ℕ) (b : Index) : digit (stamp i b) = i := by
  simp [digit,stamp,replace,Nat.unpair_pair]

theorem forget_stamp (i : ℕ) (b : Index) : forget (stamp i b) = b := by
  ext j
  by_cases h : j = 0 <;> simp [forget,stamp,replace,Nat.unpair_pair,h]

def tag (i : ℕ) (C : Col) := C.map fun p => (stamp i p.1,p.2)
def repeatAt (U : Mask) (F : List Col) :=
  (U.sort (· ≤ ·)).flatMap fun i => F.map (tag i)

theorem repeated : C ∈ repeatAt U F ↔ ∃ i ∈ U, ∃ B ∈ F, tag i B = C := by
  simp only [repeatAt,List.mem_flatMap,mem_sort,List.mem_map]

noncomputable def enter (K Z : Type) [Field K] (i : ℕ) : Chain K Z →ₗ[K] Chain K Z :=
  Span.extend fun b l => cell (stamp i b) l

noncomputable def projectAt (K Z : Type) [Field K] (i : ℕ) : Chain K Z →ₗ[K] Chain K Z :=
  Span.extend fun b l => if digit b = i then cell (forget b) l else 0

theorem entered (K Z : Type) [Field K] (i : ℕ) (C : Col) :
    enter K Z i (parse K Z C) = parse K Z (tag i C) := by
  induction C with
  | nil => simp [tag,parse]
  | cons p C ih =>
    rw [parse,map_add,map_smul,ih,enter,extend_cell]
    rfl

theorem projected (K Z : Type) [Field K] (j i : ℕ) (C : Col) :
    projectAt K Z i (parse K Z (tag j C)) = if j = i then parse K Z C else 0 := by
  induction C with
  | nil => simp [tag,parse]
  | cons p C ih =>
    rw [show tag j (p::C) = (stamp j p.1,p.2)::tag j C from rfl,parse,map_add,map_smul,ih,
      projectAt,extend_cell,digit_stamp,forget_stamp]
    split <;> simp [parse]

theorem enters (i : ℕ) (h : i ∈ U) (t : parse K Z C ∈ space K Z F) :
    parse K Z (tag i C) ∈ space K Z (repeatAt U F) := by
  rw [←entered]
  change parse K Z C ∈ (space K Z (repeatAt U F)).comap (enter K Z i)
  apply (show space K Z F ≤ _ from ?_) t
  apply Submodule.span_le.mpr
  rintro _ ⟨B,m,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,entered]
  exact space_mem K Z (repeated.mpr ⟨_,h,_,m,rfl⟩)

end Erdos1189.RankGap
