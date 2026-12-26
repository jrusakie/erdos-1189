import Erdos1189.EarlyDimension
import Erdos1189.AnchorLadders
/-! An arbitrary balanced window, with no minimum-degree hypothesis. -/
namespace Erdos1189.Spectral
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Fibre Erdos1189.Grid
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r d p h : ℕ} {u : List ℕ}
    {U : Finset ℕ} {b c : Index} {ξ : K} {y z : ℕ → ℤ} {E : Index → Index → Prop}

abbrev Panel (K : Type) [Field K] (L k r : ℕ) (u : List ℕ) := ↥(fixedWindow K L k (r+1) u)
abbrev Direction (E : Index → Index → Prop) := {a : Index × Index // E a.1 a.2}

theorem nil_term {x : Chain K Z} (w : atGround x) {l : List Z}
    (m : (b,l) ∈ x.support) : l = [] := by
  by_contra v
  have t : ground x (b,l) = 0 := by
    clear m w
    induction x using build with
    | h0 => simp
    | add x y f g => simp [f,g]
    | mul a d s =>
      rw [map_smul,ground_cell]
      cases s <;> simp [cell,Ne.symm v]
  rw [w] at t
  exact Finsupp.mem_support_iff.mp m t

theorem finite_panel (K : Type) [Field K] (L k r : ℕ) (d : u.Nodup) :
    Module.Finite K (Panel K L k r u) := by
  let T := (box k (r+1) u).toFinset
  let φ : Panel K L k r u →ₗ[K] (↥T → K) :=
    LinearMap.pi fun j => (Finsupp.lapply (j.val,[])).comp (fixedWindow K L k (r+1) u).subtype
  apply Module.Finite.of_injective φ
  rw [injective_iff_map_eq_zero]
  intro x h
  apply Subtype.ext
  apply Finsupp.ext
  rintro ⟨b,l⟩
  change x.val (b,l) = 0
  by_contra hn
  have p := Finsupp.mem_support_iff.mpr hn
  obtain ⟨v,t,a⟩ := (mem_fixed.mp x.property).1
  have g : b ∈ T := List.mem_toFinset.mpr ((mem_box d).mpr ⟨v _ p,fun i m=>a i m _ p⟩)
  rw [nil_term t p] at hn
  exact hn (congrFun h ⟨b,g⟩)

def base (K : Type) [Field K] (L k r : ℕ) (u : List ℕ) : Panel K L k r u :=
  ⟨cell 0 [],mem_fixed.mpr ⟨⟨Legal.term (by simp [Valid]),
      by simp [atGround,ground_cell],fun _ _ => .atom (by simp) _⟩,project_origin L⟩⟩

def usable (M : Direction E → Panel K L k r u → Panel K L k r u) :=
  ∀ t x, ∃ w ∈ window K ↥(range L) k (r+1) u,
    x.val - project L (bump k t.val.2 w) ∈ space K ↥(range L) (matrix L k r u) ∧
    (M t x).val - project L (bump k t.val.1 w) ∈ space K ↥(range L) (matrix L k r u)

def code (E : Index → Index → Prop) (ξ : K) (A : Placement L k U) : Direction E → K :=
  fun t => symbol L ξ A t.val.1 t.val.2

end
end Erdos1189.Spectral
