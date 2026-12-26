import Erdos1189.Accumulate

/-! A representation of the box determines all irreducible supports,
simultaneously at every degree. Each component is the complete family
of images of matchings into a fixed set of available divisors. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D G : Mask} {k x n j : ℕ} {P F : Collection}

def belowDegree (F : Collection) (j : ℕ) := F.filter fun C => C.card < j

def components (F : Collection) (x j : ℕ) : Finset (Mask × Mask) :=
  ((F.filter (fun G => G.card = j)) ×ˢ regions (pool x) (belowDegree F j)).filter
    fun b => Leads b.1 b.2

theorem mem_components : (G,D) ∈ components F x j ↔
    G ∈ F ∧ G.card = j ∧ D ∈ regions (pool x) (belowDegree F j) ∧ Leads G D := by
  simp only [components,mem_filter,mem_product,and_assoc]

def ImageOf (G D A : Mask) : Prop := A ⊆ D ∧ A.card = G.card ∧ Leads G A

theorem Leads.image_exists (l : Leads G D) : ∃ A, ImageOf G D A := by
  obtain ⟨f,i,m⟩ := l.route
  exact ⟨G.image f, image_subset_iff.mpr (fun z hz => (m z hz).1),
    card_image_of_injOn i, Route.leads (f:=f)
      ⟨i,fun z hz => ⟨mem_image_of_mem _ hz,(m z hz).2⟩⟩⟩

theorem ImageOf.all_lower (b : ImageOf G D A) : A ⊆ lower G D := by
  obtain ⟨f,i,m⟩ := b.2.2.route
  have e : G.image f = A := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun z hz => (m z hz).1)
    (b.2.1.trans (card_image_of_injOn i).symm).le
  intro d hd
  obtain ⟨g,gg,rfl⟩ := mem_image.mp (show d ∈ G.image f by rwa [e])
  exact mem_lower.mpr ⟨b.1 hd,g,gg,(m g gg).2⟩

theorem from_component (r : Represents k x F) (m : (G,D) ∈ components F x j)
    (b : ImageOf G D A) :
    IsIrreducibleCoveringSet A ∧ A.card = j ∧ ∀ d ∈ A, d ≤ x := by
  obtain ⟨g,c,d,_⟩ := mem_components.mp m
  obtain ⟨s,o⟩ := regions_mem d
  have u : A ⊆ Icc 2 x := b.1.trans (s.trans (filter_subset _ _))
  have a := (r.1 G g)
  have size := b.2.1.trans c
  have win := b.2.2.cover a.1 (pool_good u)
  refine ⟨⟨win,?_⟩,size,fun d md => (mem_Icc.mp (u md)).2⟩
  intro T t w
  have lt := card_lt_card t
  have cap := a.2.1
  obtain ⟨B,h,z⟩ := r.2 T ⟨w,by omega,fun _ e => (mem_Icc.mp (u (t.1 e))).2⟩
  have q := z.card
  exact o ⟨B,mem_filter.mpr ⟨h,by omega⟩,z.trans (sub_leads (t.1.trans b.1))⟩

theorem component_iff (r : Represents k x F) (cap : j ≤ k) :
    (IsIrreducibleCoveringSet A ∧ A.card = j ∧ ∀ d ∈ A, d ≤ x) ↔
      ∃ G D, (G,D) ∈ components F x j ∧ ImageOf G D A := by
  constructor
  · rintro ⟨ir,c,v⟩
    have s := pool_mem ir v
    obtain ⟨G,m,h⟩ := r.2 A ⟨ir.1,c.le.trans cap,v⟩
    have e := same_degree h ir (r.1 _ m).1
    have o : ¬blockedBy (belowDegree F j) A := by
      rintro ⟨C,a,z⟩
      obtain ⟨l,t⟩ := mem_filter.mp a
      exact t.ne ((same_degree z ir (r.1 C l).1).trans c)
    obtain ⟨D,d,t⟩ := regions_large s o
    exact ⟨G,D,mem_components.mpr ⟨m,e.trans c,d,h.trans (sub_leads t)⟩,t,e.symm,h⟩
  · rintro ⟨G,D,m,b⟩
    exact from_component r m b

end Erdos1189.Transport
