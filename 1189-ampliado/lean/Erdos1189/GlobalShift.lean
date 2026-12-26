import Erdos1189.TapeRecord
namespace Erdos1189.Global
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive Erdos1189.Cross
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
variable {A₀ B F V W : Raw R} {φ : R →+* K} {z : R}
variable [DecidableEq R] {G : Frame R} {J : Finset Index}

/-! Transpose without fixing a support. Set s_i = b_i+1. Then
b_i ≤ e_i ≤ b_i+1 is equivalent to e_i ≤ s_i ≤ e_i+1.
The extra unit is also used where b_i was zero. -/

def boxColumn (U : Mask) (r : ℕ) (b : Index) :=
  b.support ⊆ U ∧ ∀ i, b i ≤ r

def openRow (U : Mask) (k r : ℕ) (P : Collection) (e : Index) :=
  e ∈ ledger U k r ∧ unblocked P e.support

def lower (U : Mask) (e : Index) := corner e U

theorem down (g : along U (r+1) c) : boxColumn U r (lower U c) := by
  constructor
  · intro i m
    by_contra v
    have q : c i = 0 := Finsupp.notMem_support_iff.mp (by rwa [g.1])
    exact Finsupp.mem_support_iff.mp m (by simp [lower,corner_at,q])
  intro i
  rw [lower,corner_at]
  by_cases t : i ∈ U
  · rw [ite_eq_left t]
    have := g.2 i
    omega
  have q : c i = 0 := Finsupp.notMem_support_iff.mp (by rwa [g.1])
  simp [q]

theorem up (g : boxColumn U r b) : ∃ c, along U (r+1) c ∧ lower U c = b := by
  refine ⟨b + stepAll U,⟨?_,?_⟩,?_⟩
  · rw [plus_support,stepAll_set,union_eq_right.mpr g.1]
  · intro i
    rw [Finsupp.add_apply,stepAll_at]
    exact Nat.add_le_add (g.2 i) (by split <;> omega)
  ext i
  rw [lower,corner_at,Finsupp.add_apply,stepAll_at,Nat.add_sub_cancel]

theorem opposite (a : openRow U k r P e) (g : along U (r+1) c) :
    shape (r+1) c e ↔ shape r e (lower U c) := by
  have t := entry_iff.mp a.1
  have q : ∀ i ∈ U, c i ≠ 0 := fun _ h => Finsupp.mem_support_iff.mp (by rwa [g.1])
  have s : ∀ i ∉ U, c i = 0 := fun _ h => Finsupp.notMem_support_iff.mp (by rwa [g.1])
  have x : ∀ i ∉ U, e i = 0 :=
    fun _ h => Finsupp.notMem_support_iff.mp (fun m => h (t.1.1 m))
  constructor <;> intro w i <;> by_cases y : i ∈ U
  · have := q i y
    have p := w i
    have f := g.2 i
    rw [lower,corner_at,ite_eq_left y]
    omega
  · simp [lower,corner_at,x i y,s i y]
  · have := q i y
    have p := w i
    rw [lower,corner_at,ite_eq_left y] at p
    exact ⟨t.2.1 i y,by omega⟩
  simp [x i y,s i y]

omit [DecidableEq R] in
theorem reflected (a : confined (openRow U k r P) B) (g : along U (r+1) c) :
    byCol (r+1) c B = byRow r (lower U c) B := by
  apply dot_same a
  intro i x
  by_cases q : shape r i (lower U c) <;> simp [tick,tick_iff,opposite x g,q]

end Erdos1189.Global
