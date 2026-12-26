import Erdos1189.ShadowBudget
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Combinatorics.Hall.Finite
namespace Erdos1189.Barrier
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {P : Collection}

/-! Match an additive group to a multiplicative orbit system. An edge
means that its ratio is in a prescribed part of the target. -/

variable {I : Type} [AddGroup I] [Fintype I] {F : Finset K}

theorem rotate_matching (ρ : I → K) (nonzero : ∀ i, ρ i ≠ 0)
    (action : ∀ i j, ρ (i+j) = ρ i * ρ j)
    (size : F.card = Fintype.card I) (keep : ∀ i, ∀ x ∈ F, ρ i * x ∈ F)
    (B : K → Prop) (touch : ∀ x ∈ F, ∃ i, B (ρ i * x)) :
    ∃ f : I → K, Function.Injective f ∧ (∀ i, f i ∈ F) ∧ (∀ x ∈ F, ∃ i, f i = x) ∧
      ∀ i, ∃ y, B y ∧ f i = ρ i * y := by
  let E (i : I) := F.filter fun v => ∃ y, B y ∧ v = ρ i * y
  have w (x : K) : ∃ i : I, x ∈ F → B (ρ i * x) := by
    by_cases q : x ∈ F
    · obtain ⟨i,t⟩ := touch x q
      exact ⟨i,fun _ => t⟩
    exact ⟨0,fun h => (q h).elim⟩
  choose b e using w
  have h (S : Finset I) : S.card ≤ (S.biUnion E).card := by
    let shift : I × K → I × K := fun (i,x) => (i+b x,ρ (i+b x) * x)
    have q : Set.MapsTo shift ↑(S ×ˢ F) ↑((univ : Finset I) ×ˢ (S.biUnion E)) := by
      rintro ⟨i,x⟩ t
      obtain ⟨n,m⟩ := mem_product.mp t
      exact mem_product.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨i,n,mem_filter.mpr
        ⟨keep _ x m,_,e x m,by simp [shift,action,mul_assoc]⟩⟩⟩
    have d : Function.Injective shift := by
      rintro ⟨i,x⟩ ⟨j,y⟩ r
      obtain ⟨a,c⟩ := Prod.mk.inj r
      rw [a] at c
      have g := mul_left_cancel₀ (nonzero _) c
      subst y
      exact Prod.ext (add_right_cancel a) rfl
    have u := card_le_card_of_injOn _ q d.injOn
    rw [card_product,card_product,card_univ,size,mul_comm (Fintype.card I)] at u
    exact Nat.le_of_mul_le_mul_right u Fintype.card_pos
  obtain ⟨f,d,v⟩ := (all_card_le_biUnion_card_iff_existsInjective' E).mp h
  have r (i : I) := (mem_filter.mp (v i))
  refine ⟨f,d,fun i => (r i).1,?_,fun i => (r i).2⟩
  have c : univ.image f = F := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun i _ => (r i).1)
    rw [card_image_of_injective _ d,card_univ,size]
  intro x m
  rw [←c] at m
  obtain ⟨i,_,e⟩ := mem_image.mp m
  exact ⟨i,e⟩

end
end Erdos1189.Barrier
