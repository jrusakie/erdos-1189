import Erdos1189.Product

/-! Supports distinguish the row types even after substitution. -/
namespace Erdos1189.Box
open Finset
open scoped Classical
noncomputable section

variable {V R W T : Type}

structure Separated (P : Plan V R) : Prop where
  live : ∀ r, (P.scope r).Nonempty
  inj : Function.Injective P.scope

theorem graft_separated {P : Plan V R} {Q : Plan W T} (r₀ : R)
    (a : Separated P) (b : Separated Q) : Separated (graft P Q r₀) := by
  constructor
  · rintro (r|t)
    · exact (a.live r).image _
    · exact ((a.live r₀).image _).mono subset_union_left
  have mid (r t) : (graft P Q r₀).scope (.inl r) ≠ (graft P Q r₀).scope (.inr t) := by
    intro he
    obtain ⟨j,hj⟩ := b.live t
    have hh : Sum.inr j ∈ (graft P Q r₀).scope (.inr t) :=
      mem_union_right _ (mem_image_of_mem _ hj)
    rw [← he] at hh
    simp [graft] at hh
  rintro (r|s) (t|u) he
  · apply congrArg Sum.inl
    apply a.inj
    ext i
    simpa [graft] using (show Sum.inl i ∈ (graft P Q r₀).scope (.inl r) ↔
      Sum.inl i ∈ (graft P Q r₀).scope (.inl t) by rw [he])
  · exact (mid r u he).elim
  · exact (mid t s he.symm).elim
  · apply congrArg Sum.inr
    apply b.inj
    ext i
    simpa [graft] using (show Sum.inr i ∈ (graft P Q r₀).scope (.inr s) ↔
      Sum.inr i ∈ (graft P Q r₀).scope (.inr u) by rw [he])

theorem rect_separated (p q e : ℕ) : Separated (rect p q e) := by
  constructor
  · rintro (_|(_|_)) <;> simp [rect]
  · rintro (_|(_|_)) (_|(_|_)) he <;> try rfl
    all_goals simp [rect,Finset.ext_iff] at he

namespace Group
variable {J I K L : Type}
  [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]
  [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]

theorem separated (g : Group J I) : Separated g.plan := by
  constructor
  · rintro (_| (j| (j| i))) <;> simp [plan]
  · rintro (_| (j| (j| i))) (_| (k| (k| l))) he <;> try rfl
    all_goals
      have hh := Finset.ext_iff.mp he none
      simp only [plan,child,leaf,mem_insert,mem_singleton] at he hh
      simp at hh
    · have h := Finset.ext_iff.mp he (child k)
      simp [child] at h
    · simpa using he
    · have h := Finset.ext_iff.mp he (leaf l)
      simp [leaf] at h
    · have h := Finset.ext_iff.mp he (child j)
      simp [child] at h
    · have h := Finset.ext_iff.mp he (child j)
      simp [child] at h
      rw [h]
    · have h := Finset.ext_iff.mp he (leaf i)
      simp [leaf] at h
    · have h := Finset.ext_iff.mp he (leaf i)
      simp [leaf] at h
      rw [h]

theorem product_separated (g : Group J I) (h : Group K L) :
    Separated (g.product h) := by
  constructor
  · rintro (r| (s| ⟨i,j⟩))
    · exact ((separated g).live r).image _
    · exact ((separated h).live s).image _
    · exact insert_nonempty _ _
  have mid (r s) : (g.product h).scope (.inl r) ≠ (g.product h).scope (.inr (.inl s)) := by
    intro he
    obtain ⟨i,hi⟩ := (separated g).live r
    have hh : Sum.inl i ∈ (g.product h).scope (.inl r) := mem_image_of_mem _ hi
    rw [he] at hh
    simp [product] at hh
  have ca (r i j) : (g.product h).scope (.inl r) ≠ (g.product h).scope (finalRow i j) := by
    intro he
    have hh : Sum.inr (leaf j) ∈ (g.product h).scope (finalRow i j) := by simp [product,finalRow]
    rw [← he] at hh
    simp [product] at hh
  have cb (s i j) : (g.product h).scope (.inr (.inl s)) ≠
      (g.product h).scope (finalRow i j) := by
    intro he
    have hh : Sum.inl (leaf i) ∈ (g.product h).scope (finalRow i j) := by simp [product,finalRow]
    rw [← he] at hh
    simp [product] at hh
  rintro (r| (s| ⟨i,j⟩)) (t| (u| ⟨x,y⟩)) he
  · apply congrArg Sum.inl
    apply (separated g).inj
    ext a
    simpa [product] using (Finset.ext_iff.mp he (Sum.inl a))
  · exact (mid r u he).elim
  · exact (ca r x y he).elim
  · exact (mid t s he.symm).elim
  · apply congrArg Sum.inr
    apply congrArg Sum.inl
    apply (separated h).inj
    ext a
    simpa [product] using (Finset.ext_iff.mp he (Sum.inr a))
  · exact (cb s x y he).elim
  · exact (ca t i j he.symm).elim
  · exact (cb u i j he.symm).elim
  · have eq₁ := Finset.ext_iff.mp he (.inl (leaf i))
    have eq₂ := Finset.ext_iff.mp he (.inr (leaf j))
    simp [product,leaf] at eq₁ eq₂
    rw [eq₁,eq₂]

end Group
end
end Erdos1189.Box
