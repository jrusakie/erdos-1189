import Erdos1189.Deficiency

/-! A simultaneous Pareto frontier, one label set per component.
For this direction of optimization the final Hall trimming is safe. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D G : Mask} {k x n j t : ℕ} {P F : Collection}

theorem Earlier.trans (a : Earlier A B) (b : Earlier B C) : Earlier A C :=
  ⟨a.1.trans b.1,fun t => (b.2 t).trans (a.2 t)⟩

theorem ImageOf.earlier (b : ImageOf G D A) (pos : ∀ i ∈ G, 1 < i) : Earlier A G := by
  refine ⟨b.2.1,fun t => ?_⟩
  have v := b.2.2 (upto G t) (mem_powerset.mpr (filter_subset _ _))
  apply v.trans
  apply card_le_card
  intro d m
  obtain ⟨a,c,g,p⟩ := mem_lower.mp m
  obtain ⟨z,u⟩ := mem_upto.mp g
  exact mem_upto.mpr ⟨a,(Nat.le_of_dvd (Nat.zero_lt_one.trans (pos c z)) p).trans u⟩

def refined (F : Collection) (x j : ℕ) :=
  ((F.filter (fun G => G.card = j)) ×ˢ maxima (pool x) (belowDegree F j)).filter
    fun b => Leads b.1 b.2

theorem mem_refined : (G,D) ∈ refined F x j ↔
    G ∈ F ∧ G.card = j ∧ D ∈ maxima (pool x) (belowDegree F j) ∧ Leads G D := by
  simp only [refined,mem_filter,mem_product,and_assoc]

theorem refined_sub : refined F x j ⊆ components F x j := by
  rintro ⟨G,D⟩ m
  obtain ⟨a,c,h,l⟩ := mem_refined.mp m
  exact mem_components.mpr ⟨a,c,(mem_filter.mp h).1,l⟩

def selected (F : Collection) (x j : ℕ) :=
  (refined F x j).image fun b => cheapest b.1 b.2

theorem selected_ok (r : Represents k x F) (m : A ∈ selected F x j) :
    IsIrreducibleCoveringSet A ∧ A.card = j ∧ ∀ d ∈ A, d ≤ x := by
  obtain ⟨⟨G,D⟩,v,rfl⟩ := mem_image.mp m
  exact from_component r (refined_sub v) (cheapest_image (mem_filter.mp v).2)

theorem selected_complete (r : Represents k x F) (cap : j ≤ k) (h : IsIrreducibleCoveringSet A)
    (c : A.card = j) (hi : ∀ d ∈ A, d ≤ x) :
    ∃ B ∈ selected F x j, Earlier B A := by
  obtain ⟨G,D,d,b⟩ := (component_iff r cap).mp ⟨h,c,hi⟩
  obtain ⟨g,e,t,_⟩ := mem_components.mp d
  obtain ⟨p,o⟩ := regions_mem t
  have v := pool_good (filter_subset _ _ : pool x ⊆ Icc 2 x)
  obtain ⟨Y,y,s⟩ := extend_free v p o
  have z := (sub_leads b.1).trans s
  have m : (G,Y) ∈ refined F x j := mem_refined.mpr ⟨g,e,y,b.2.2.trans z⟩
  obtain ⟨C,a⟩ := z.image_exists
  have u : ImageOf G Y C := ⟨a.1,a.2.1.trans b.2.1,b.2.2.trans a.2.2⟩
  exact ⟨_,mem_image_of_mem _ m,(cheapest_earlier u).trans (a.earlier h.1.1)⟩

theorem Earlier.pairing (a : Earlier A B) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑B ∧ B.image f = A ∧ ∀ i ∈ B, f i ≤ i := by
  let R (i : B) := upto A i.val
  have h : ∀ T : Finset B, T.card ≤ (T.biUnion R).card := by
    intro T
    by_cases v : T.Nonempty
    · obtain ⟨t,m,w⟩ := exists_max_image T Subtype.val v
      have sub : T.image Subtype.val ⊆ upto B t.val := by
        intro z hz
        obtain ⟨b,l,rfl⟩ := mem_image.mp hz
        exact mem_upto.mpr ⟨b.property,w b l⟩
      have l := card_le_card sub
      rw [card_image_of_injective _ Subtype.val_injective] at l
      exact l.trans ((a.2 _).trans (card_le_card (subset_biUnion_of_mem R m)))
    rw [not_nonempty_iff_eq_empty.mp v,card_empty]
    exact Nat.zero_le _
  obtain ⟨g,i,z⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp h
  let f (n : ℕ) := if e : n ∈ B then g ⟨n,e⟩ else 0
  have m (n : ℕ) (e : n ∈ B) : f n = g ⟨n,e⟩ := dite_eq_left e
  have inj : Set.InjOn f ↑B := by
    intro u hu v hv eq
    rw [m u hu,m v hv] at eq
    exact congrArg Subtype.val (i eq)
  have fz (n : ℕ) (e : n ∈ B) : f n ∈ A ∧ f n ≤ n := by
    rw [m n e]
    exact mem_upto.mp (z ⟨n,e⟩)
  exact ⟨f,inj,eq_of_subset_of_card_le (image_subset_iff.mpr fun n e => (fz n e).1)
    (a.1.trans (card_image_of_injOn inj).symm).le,fun n e => (fz n e).2⟩

end Erdos1189.Transport
