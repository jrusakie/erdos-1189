import Erdos1189.Components

/-! No assumption that the largest moduli form an interval.
Within one component the exact spectrum is a final segment of the
available divisors. The same computation works at all degrees. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D G : Mask} {k x n j t : ℕ} {P F : Collection}

def upto (D : Mask) (n : ℕ) := D.filter (· ≤ n)

theorem mem_upto : t ∈ upto D n ↔ t ∈ D ∧ t ≤ n := mem_filter

theorem Leads.through (l : Leads G D) (a : n ∈ lower G D) :
    ∃ A, ImageOf G D A ∧ n ∈ A := by
  obtain ⟨f,i,m⟩ := l.route
  suffices ∃ g, Route G D g ∧ n ∈ G.image g by
    obtain ⟨g,⟨b,w⟩,s⟩ := this
    exact ⟨G.image g,⟨image_subset_iff.mpr (fun z hz => (w z hz).1),
      card_image_of_injOn b,Route.leads (f:=g)
        ⟨b,fun z hz => ⟨mem_image_of_mem _ hz,(w z hz).2⟩⟩⟩,s⟩
  by_cases e : n ∈ G.image f
  · exact ⟨f,⟨i,m⟩,e⟩
  obtain ⟨nd,z,hz,dv⟩ := mem_lower.mp a
  let g (t : ℕ) := if t = z then n else f t
  refine ⟨g,⟨?_,?_⟩,mem_image.mpr ⟨z,hz,ite_eq_left rfl⟩⟩
  · intro u hu v hv eq
    by_cases h : u = z <;> by_cases q : v = z <;> simp only [g,h,q,ite_true,ite_false] at eq
    · exact h.trans q.symm
    · exact False.elim (e (mem_image.mpr ⟨v,hv,eq.symm⟩))
    · exact False.elim (e (mem_image.mpr ⟨u,hu,eq⟩))
    · exact i hu hv eq
  · intro u hu
    by_cases h : u = z
    · subst u; simpa [g] using And.intro nd dv
    simpa [g,h] using m u hu

def terminal (G D : Mask) := (lower G D).filter fun n => Leads G (upto D n)

theorem terminal_iff :
    n ∈ terminal G D ↔ ∃ A, ImageOf G D A ∧ IsGreatest (A : Set ℕ) n := by
  constructor
  · intro m
    obtain ⟨a,l⟩ := mem_filter.mp m
    obtain ⟨nd,c,v,p⟩ := mem_lower.mp a
    obtain ⟨A,b,h⟩ := l.through (mem_lower.mpr ⟨mem_upto.mpr ⟨nd,le_rfl⟩,c,v,p⟩)
    exact ⟨A,⟨b.1.trans (filter_subset _ _),b.2⟩,h,fun _ e => (mem_upto.mp (b.1 e)).2⟩
  · rintro ⟨A,b,h⟩
    exact mem_filter.mpr ⟨b.all_lower h.1,b.2.2.trans
      (sub_leads (fun _ m => mem_upto.mpr ⟨b.1 m,h.2 m⟩))⟩

theorem terminal_final (e : n ∈ terminal G D) (le : n ≤ t) (u : t ∈ lower G D) :
    t ∈ terminal G D :=
  mem_filter.mpr ⟨u,(mem_filter.mp e).2.trans (sub_leads (fun _ m =>
    mem_upto.mpr ⟨(mem_upto.mp m).1,(mem_upto.mp m).2.trans le⟩))⟩

def spectrum (F : Collection) (x j : ℕ) :=
  (components F x j).biUnion fun b => terminal b.1 b.2

theorem spectrum_iff (r : Represents k x F) (cap : j ≤ k) :
    n ∈ spectrum F x j ↔ n ∈ largestModulus j ∧ n ≤ x := by
  constructor
  · intro m
    obtain ⟨⟨G,D⟩,b,a⟩ := mem_biUnion.mp m
    obtain ⟨A,v,h⟩ := terminal_iff.mp a
    obtain ⟨i,c,u⟩ := from_component r b v
    exact ⟨⟨A,i,c,h⟩,u _ h.1⟩
  · rintro ⟨⟨A,i,c,h⟩,l⟩
    obtain ⟨G,D,m,b⟩ := (component_iff r cap).mp
      ⟨i,c,fun _ e => (h.2 e).trans l⟩
    exact mem_biUnion.mpr ⟨(G,D),m,terminal_iff.mpr ⟨A,b,h⟩⟩

def allHeights (k x j : ℕ) := spectrum (generators k x).1 x j

theorem allHeights_iff (cap : j ≤ k) :
    n ∈ allHeights k x j ↔ n ∈ largestModulus j ∧ n ≤ x :=
  spectrum_iff (generator_rep k x) cap

end Erdos1189.Transport
