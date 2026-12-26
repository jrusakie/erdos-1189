import Erdos1189.ProfileTypes
namespace Erdos1189.Profile
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}
variable {f : ℕ → Mask} {Q : Mask → Prop} [DecidablePred Q] {B : Raw R} {M : List Index}
    {G : Mask} {y₀ : Index}

/-! Replace literal supports by their types as recipients or as sources
of divisibility matchings. All multiplicities, including ties, count. -/

def recipient (P : Collection) (d : ℕ) :=
  (P.biUnion id).filter fun i => d ∣ i

def donor (A : Mask) (d : ℕ) := A.filter fun i => i ∣ d

theorem transfer_target (h : types (recipient P) A = types (recipient P) S)
    (m : G ∈ P) (u : Leads G A) : Leads G S := by
  obtain ⟨v,j,p⟩ := aligns h
  obtain ⟨q,t,r⟩ := u.route
  apply Route.leads (f:=v ∘ q)
  refine ⟨j.comp t (fun i a => (r i a).1),?_⟩
  intro i a
  obtain ⟨b,y⟩ := r i a
  obtain ⟨c,z⟩ := p _ b
  have g : i ∈ recipient P (q i) := mem_filter.mpr ⟨mem_biUnion.mpr ⟨G,m,a⟩,y⟩
  rw [←z] at g
  exact ⟨c,(mem_filter.mp g).2⟩

theorem transfer_source (h : types (donor G) A = types (donor G) S)
    (u : Leads A G) : Leads S G := by
  obtain ⟨v,j,p⟩ := aligns h.symm
  obtain ⟨q,t,r⟩ := u.route
  apply Route.leads (f:=q ∘ v)
  refine ⟨t.comp j (fun i a => (p i a).1),?_⟩
  intro i a
  obtain ⟨c,z⟩ := p i a
  have g : q (v i) ∈ donor G (v i) := mem_filter.mpr (r _ c)
  rw [z] at g
  exact mem_filter.mp g

theorem recipients (P : Collection) : respects (recipient P) (free P) := by
  intro A S h
  refine ⟨?_,?_⟩
  · intro l
    apply conflicts_free.mpr
    rintro ⟨G,g,y⟩
    exact conflicts_free.mp l ⟨G,g,transfer_target h.symm g y⟩
  intro l
  apply conflicts_free.mpr
  rintro ⟨G,g,y⟩
  exact conflicts_free.mp l ⟨G,g,transfer_target h g y⟩

theorem donors (A : Mask) : respects (donor A) (toTarget A) := by
  intro G S h
  rw [toTarget,toTarget,yes_iff,yes_iff]
  exact ⟨transfer_source h,transfer_source h.symm⟩

end Erdos1189.Profile
