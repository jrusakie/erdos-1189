import Erdos1189.FlagAnswer
namespace Erdos1189.Flags
open Finset Matrix Erdos1189.Register Erdos1189.Rotation
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A B : Finset ℕ} {a z : ℕ → ℕ}
    {M : Machine K ℕ}

/-! Universal bound on the number of records, in terms of the width
on marked words alone. The code used here to count spaces is NOT a
list of spaces supplied to the optimization routine. -/

theorem identify (M : Machine K ℕ) :
    ∃ f : Space M → (M.state → M.state → K), Function.Injective f := by
  have t (V : Space M) : ∃ A : Matrix M.state M.state K,
      (∀ v, A *ᵥ v ∈ V) ∧ (∀ v ∈ V, A *ᵥ v = v) := by
    obtain ⟨Q,h⟩ := Submodule.exists_isCompl V
    refine ⟨LinearMap.toMatrix' (V.projection Q h),?_,?_⟩
    · intro v
      rw [LinearMap.toMatrix'_mulVec]
      exact Submodule.projection_apply_mem h v
    intro v m
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_left h ⟨v,m⟩
  choose A p r using t
  refine ⟨fun V i j => A V i j,fun V W e => ?_⟩
  have u : A V = A W := by ext i j; exact congrFun (congrFun e i) j
  apply le_antisymm
  · intro v h
    rw [←r _ _ h,u]
    exact p _ _
  intro v h
  rw [←r _ _ h,←u]
  exact p _ _

theorem records [Fintype K] (M : Machine K ℕ) (k : ℕ) (cost : Finset ℕ → ℚ) (u : List ℕ) :
    (table M k cost u).card ≤ (k+1) * (Fintype.card K ^ (width M * width M))^2 := by
  obtain ⟨f,t⟩ := identify M
  let C := M.state → M.state → K
  let g (S : Finset ℕ) := (S.card,f (flow M S u).1,f (flow M S u).2)
  have z : (table M k cost u).card ≤
      ((range (k+1)) ×ˢ (univ : Finset (C × C))).card := by
    apply card_le_card_of_injOn g
    · intro S m
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (legal_keys m).2),mem_univ _⟩
    intro S h T l e
    obtain ⟨c,w⟩ := Prod.mk.inj e
    obtain ⟨a,b⟩ := Prod.mk.inj w
    exact injective_keys h l (Prod.ext c (Prod.ext (t a) (t b)))
  simpa only [C,card_product,card_range,card_univ,Fintype.card_prod,Fintype.card_fun,
    width,pow_mul,sq] using z

theorem binary_records (M : Machine Binary ℕ) (k : ℕ) (cost : Finset ℕ → ℚ) (u : List ℕ) :
    (table M k cost u).card ≤ (k+1) * (2 ^ (width M * width M))^2 := by
  simpa only [Binary,ZMod.card] using records M k cost u

end
end Erdos1189.Flags
