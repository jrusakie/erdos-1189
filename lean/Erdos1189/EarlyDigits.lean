import Erdos1189.EarlyCombine
/-! An arbitrary collection of output digits, including any prefix during splitting. -/
namespace Erdos1189.Spectral
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Fibre Erdos1189.Grid
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r d p h : ℕ} {u : List ℕ}
    {U : Finset ℕ} {b c : Index} {ξ : K} {y z : ℕ → ℤ} {E : Index → Index → Prop}

variable {T : Type} {M : Direction E → Panel K L k r u → Panel K L k r u}

def assembled (M : Direction E → Panel K L k r u → Panel K L k r u)
    (D : T → Finset (Direction E)) (w : T → Direction E → ℕ) (j : T) :=
  combine K u.toFinset M (w j) (D j).toList

def branches (M : Direction E → Panel K L k r u → Panel K L k r u)
    (D : T → Finset (Direction E)) (w : T → Direction E → ℕ) :=
  strings (projectedRelations K L k r u) (base K L k r u) (assembled M D w)

theorem branch_limit (d : u.Nodup) (M : Direction E → Panel K L k r u → Panel K L k r u)
    (D : T → Finset (Direction E)) (w : T → Direction E → ℕ) :
    (branches M D w).Finite ∧ (branches M D w).ncard ≤
      dropRank (fixedWindow K L k (r+1) u) (projectedRelations K L k r u) := by
  let _ := finite_panel K L k r d
  exact ⟨finite_strings ..,string_limit ..⟩

theorem digits (a : u.toFinset.card = k) (p : 0 < L) (η : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ u.toFinset, i ∣ L) (d : u.Nodup) (f : equalWeight L u.toFinset E)
    (m : usable M) (q : Placement L k u.toFinset)
    {D : T → Finset (Direction E)} {w : T → Direction E → ℕ} {h j g : T → ℕ}
    (l : ∀ i, h i ∈ u.toFinset) (t : ∀ i, j i ∈ u.toFinset) (z : ∀ i, g i ∣ L)
    (b : ∀ i, realizes u.toFinset L (h i) (j i) (g i) (D i) (w i)) :
    ∃ y ∈ branches M D w, ∀ i n, y i = (ξ^(L/g i))^n ↔
       n + q.val.2 (h i) ≡ q.val.2 (j i) [MOD g i] := by
  obtain ⟨e,g₀,g₁,g₂⟩ := admissible a p η v d f m q
  refine ⟨fun i => reading u.toFinset (D i) (w i) (code E ξ q),⟨e,g₀,g₁,?_⟩,
    fun i => read_digit a p η f q (l i) (t i) (b i) (z i)⟩
  intro i x
  simpa only [assembled,toList_toFinset] using
    combined (M:=M) (l:=e) (ρ:=code E ξ q) u.toFinset g₂ (w i) (nodup_toList (D i)) x

end
end Erdos1189.Spectral
