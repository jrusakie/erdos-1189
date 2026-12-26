import Erdos1189.GlobalAnswer
namespace Erdos1189.Profile
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}
variable {f : ℕ → Mask} {Q : Mask → Prop} [DecidablePred Q] {B : Raw R} {M : List Index}
    {G : Mask} {y₀ : Index}

/-! Label types for a particular divisibility query. Equal multiplicities
of types suffice. No list of forbidden target sets needs to be expanded. -/

def types (f : ℕ → Mask) (A : Mask) := A.val.map f

theorem join (g : Disjoint A S) : types f (A ∪ S) = types f A + types f S := by
  rw [←disjUnion_eq_union _ _ g]
  exact Multiset.map_add _ _ _

theorem same_count (h : types f A = types f S) (p : Mask → Prop) [DecidablePred p] :
    (A.filter (fun i => p (f i))).card = (S.filter (fun i => p (f i))).card := by
  have t := congrArg (fun s => (Multiset.filter p s).card) h
  simp only [types,Multiset.filter_map,Multiset.card_map] at t
  exact t

theorem aligns (h : types f A = types f S) :
    ∃ v : ℕ → ℕ, Set.InjOn v A ∧ ∀ i ∈ A, v i ∈ S ∧ f (v i) = f i := by
  let R (i : A) := S.filter (fun j => f j = f i)
  have hc : ∀ F : Finset A, F.card ≤ (F.biUnion R).card := by
    intro F
    let V := F.image (fun i : A => f i)
    apply le_trans (b:=(A.filter fun i => f i ∈ V).card)
    · apply card_le_card_of_injOn Subtype.val
      · intro i m
        exact mem_filter.mpr ⟨i.property,mem_image_of_mem _ m⟩
      exact Subtype.val_injective.injOn
    rw [same_count h (· ∈ V)]
    apply card_le_card
    intro j m
    obtain ⟨t,a⟩ := mem_filter.mp m
    obtain ⟨i,g,q⟩ := mem_image.mp a
    exact mem_biUnion.mpr ⟨i,g,mem_filter.mpr ⟨t,q.symm⟩⟩
  obtain ⟨g,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp hc
  let v (i : ℕ) := if m : i ∈ A then g ⟨i,m⟩ else 0
  have eq (i : ℕ) (m : i ∈ A) : v i = g ⟨i,m⟩ := dite_eq_left m
  refine ⟨v,?_,?_⟩
  · intro i m j n t
    rw [eq i m,eq j n] at t
    exact congrArg Subtype.val (inj t)
  intro i m
  rw [eq _ m]
  exact mem_filter.mp (ok ⟨i,m⟩)

def respects (f : ℕ → Mask) (Q : Mask → Prop) :=
  ∀ A S, types f A = types f S → (Q A ↔ Q S)

end Erdos1189.Profile
