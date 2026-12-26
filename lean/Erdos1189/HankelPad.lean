import Erdos1189.RegisterAlgebra
namespace Erdos1189.Hankel
open Finset Matrix Erdos1189.Register
noncomputable section
open scoped Classical
variable {K α : Type} [Field K] {d : ℕ → Finset α} {M N : Machine K α}
    {p q u v w : List ℕ} {i j r k n : ℕ} {a : ℕ → α}

/-! Pad a finite vector space into a common register and extend
the encoder linearly from any prescribed subspace. -/

variable {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

def up (K : Type) [Field K] (n r : ℕ) : (Fin n → K) →ₗ[K] (Fin r → K) where
  toFun x j := if h : j.val < n then x ⟨j.val,h⟩ else 0
  map_add' x y := by ext j; by_cases h : j.val < n <;> simp [h]
  map_smul' t x := by ext j; by_cases h : j.val < n <;> simp [h]

def down (K : Type) [Field K] (h : n ≤ r) : (Fin r → K) →ₗ[K] (Fin n → K) where
  toFun y i := y (Fin.castLE h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem retract (h : n ≤ r) (x : Fin n → K) : down K h (up K n r x) = x := by
  ext j
  simp [down,up,j.isLt]

theorem pad (P : Submodule K V) (h : Module.finrank K P ≤ r) :
    ∃ (E : V →ₗ[K] (Fin r → K)) (D : (Fin r → K) →ₗ[K] V),
      ∀ v ∈ P, D (E v) = v := by
  let n := Module.finrank K P
  let e : P ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi,Fintype.card_fin])
  obtain ⟨f,t⟩ := LinearMap.exists_extend ((up K n r).comp e.toLinearMap)
  refine ⟨f,P.subtype.comp (e.symm.toLinearMap.comp (down K h)),fun v m => ?_⟩
  have b : f v = up K n r (e ⟨v,m⟩) :=
    DFunLike.congr_fun t (⟨v,m⟩ : P)
  change (e.symm (down K h (f v)) : V) = v
  rw [b,retract,LinearEquiv.symm_apply_apply]

end
end Erdos1189.Hankel
