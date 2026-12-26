import Erdos1189.Transport
/-! Divisibility matching with explicit positive and negative certificates.
At every search extension only the two sides of a bipartite graph are scanned. -/
namespace Erdos1189.Transport.Direct
open Finset Grid
variable {A B C D G M R U T : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

def sources (R D : Mask) (f : ℕ → ℕ) :=
  R.filter fun r => ∃ d ∈ D, f d ∣ r

def edge (R D : Mask) (f : ℕ → ℕ) : Option (ℕ × ℕ) :=
  if e : (sources R D f).Nonempty then
    let r := (sources R D f).min' e
    have t : (D.filter fun d => f d ∣ r).Nonempty :=
      by
        obtain ⟨d,m,t⟩ := (mem_filter.mp (min'_mem _ e)).2
        exact ⟨d,mem_filter.mpr ⟨m,t⟩⟩
    some (r,(D.filter fun d => f d ∣ r).min' t)
  else none

theorem edge_hit (h : edge R D f = some (a,b)) : a ∈ R ∧ b ∈ D ∧ f b ∣ a := by
  unfold edge at h
  split at h
  next e =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨(mem_filter.mp (min'_mem _ e)).1,mem_filter.mp (min'_mem _ _)⟩
  · contradiction

theorem edge_miss (h : edge R D f = none) (u : a ∈ R) (v : b ∈ D) (p : f b ∣ a) :
    False := by
  unfold edge at h
  split at h
  · contradiction
  next n => exact n ⟨a,mem_filter.mpr ⟨u,b,v,p⟩⟩

def Deficient (G D T : Mask) := T ⊆ G ∧ (lower T D).card < T.card

theorem deficient_reject (h : Deficient G D T) : ¬Leads G D :=
  fun l => h.2.not_ge (l T (mem_powerset.mpr h.1))

theorem stuck (e : edge R (D \ M.image f) id = none)
    (n : edge R (M \ R) f = none) (z : a ∉ M) (l : a ∈ R) (w : R ⊆ G) :
    Deficient G D R := by
  have b : lower R D ⊆ (R.erase a).image f := by
    intro d h
    obtain ⟨p,r,u,v⟩ := mem_lower.mp h
    have y : d ∈ M.image f := by
      by_contra x
      exact edge_miss e u (mem_sdiff.mpr ⟨p,x⟩) v
    obtain ⟨b,t,rfl⟩ := mem_image.mp y
    have h : b ∈ R := by
      by_contra x
      exact edge_miss n u (mem_sdiff.mpr ⟨t,x⟩) v
    exact mem_image.mpr ⟨b,mem_erase.mpr ⟨fun g => z (g ▸ t),h⟩,rfl⟩
  exact ⟨w,((card_le_card b).trans card_image_le).trans_lt (card_erase_lt_of_mem l)⟩

end Erdos1189.Transport.Direct
