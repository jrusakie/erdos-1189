import Erdos1189.EarlyDigits
/-! An early stopping rule involving only subspace arithmetic. -/
namespace Erdos1189.Spectral
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Fibre Erdos1189.Grid
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r d p h : ℕ} {u : List ℕ}
    {U : Finset ℕ} {b c : Index} {ξ : K} {y z : ℕ → ℤ} {E : Index → Index → Prop}

def flow (K : Type) [Field K] (L k : ℕ) (b : Index) :
    Chain K ↥(range L) →ₗ[K] Chain K ↥(range L) :=
  (project L).comp (bump k b)

def spanning (K : Type) [Field K] (L k r : ℕ) (u : List ℕ) (E : Index → Index → Prop) :=
  let Z := ↥(range L)
  let F := fixedWindow K L k (r+1) u
  let R := space K Z (matrix L k r u)
  ∀ b c, E b c → F ≤
    (window K Z k (r+1) u ⊓ (F ⊔ R).comap (flow K L k b)).map (flow K L k c) ⊔ R

theorem spanning_iff :
    spanning K L k r u E ↔
      ∃ M : Direction E → Panel K L k r u → Panel K L k r u, usable M := by
  let R := space K ↥(range L) (matrix L k r u)
  constructor
  · intro a
    have e (t : Direction E) (x : Panel K L k r u) :
        ∃ y : Panel K L k r u, ∃ w ∈ window K ↥(range L) k (r+1) u,
          x.val - project L (bump k t.val.2 w) ∈ R ∧
          y.val - project L (bump k t.val.1 w) ∈ R := by
      obtain ⟨i,⟨w,⟨m,n⟩,rfl⟩,j,p,h⟩ := Submodule.mem_sup.mp (a _ _ t.property x.property)
      obtain ⟨z,f,q,g,r⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp n)
      refine ⟨⟨z,f⟩,w,m,?_,?_⟩
      · change x.val - flow K L k t.val.2 w ∈ R
        rwa [←h,add_sub_cancel_left]
      · change z - flow K L k t.val.1 w ∈ R
        rw [←r,sub_add_cancel_left]
        exact R.neg_mem g
    choose M h using e
    exact ⟨M,h⟩
  rintro ⟨M,h⟩ b c s x m
  let t : Direction E := ⟨(b,c),s⟩
  let y : Panel K L k r u := ⟨x,m⟩
  obtain ⟨w,e,j,i⟩ := h t y
  refine Submodule.mem_sup.mpr ⟨_,⟨w,⟨e,?_⟩,rfl⟩,_,j,?_⟩
  · apply Submodule.mem_comap.mpr
    refine Submodule.mem_sup.mpr ⟨_,(M t y).property,_,R.neg_mem i,?_⟩
    rw [←sub_eq_add_neg,sub_sub_cancel]
    rfl
  · change project L (bump k c w) + (x - project L (bump k c w)) = x
    abel

end
end Erdos1189.Spectral
