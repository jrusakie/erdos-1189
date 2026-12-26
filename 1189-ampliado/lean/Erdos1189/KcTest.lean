import Erdos1189.KcIndex

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

abbrev Links := Finset (ℕ × ℕ)

variable {s : ℕ} {b n p g : Word} {F G : ℕ → Links} {V R : Scope} {T : Links}

/-- Projection of the rows of a test at any allowed letter of the test gate. -/
structure Probe (s : ℕ) (b : Word) (F G : ℕ → Links) (V R : Scope) (T : Links) : Prop where
  many : 3 ≤ s
  space : ∀ i ∈ range s, 2 * s < b i
  fcost : ∀ i ∈ range s, (F i).card ≤ s-1
  gcost : ∀ i ∈ range s, (G i).card ≤ b i - 1
  tcost : T.card ≤ s
  vsize : s ≤ V.card
  rsize : s ≤ R.card
  cover : ∀ z ∈ V, ∀ u : Word, (∀ i ∈ range s, u i < b i ∧ (z,u i) ∉ F i) →
    ∀ x ∈ R, (z,x) ∈ T ∨ ∃ i ∈ range s, (u i,x) ∈ G i

def Negative (s : ℕ) (b : Word) (G : ℕ → Links) (n : Word) : Prop :=
  ∀ i ∈ range s, n i < b i ∧ ∀ x, (n i,x) ∉ G i

def Witness (s : ℕ) (b : Word) (F G : ℕ → Links) (p g : Word) : Prop :=
  ∀ i ∈ range s, p i < b i ∧ (∀ z, (z,p i) ∉ F i) ∧ ∀ x, (p i,x) ∈ G i → x = g i

theorem Probe.negative (h : Probe s b F G V R T) : ∃ n, Negative s b G n := by
  have one (i : ℕ) (hi : i ∈ range s) : ∃ y < b i, ∀ x, (y,x) ∉ G i := by
    have := h.space i hi
    have : ((G i).image Prod.fst).card < (range (b i)).card := by
      rw [card_range]
      exact lt_of_le_of_lt (card_image_le.trans (h.gcost i hi)) (by omega)
    obtain ⟨y,hy,ny⟩ := fresh_of_lt this
    exact ⟨y,mem_range.mp hy, fun x m => ny (mem_image.mpr ⟨(y,x),m,rfl⟩)⟩
  choose! n l r using one
  exact ⟨n,fun i hi => ⟨l i hi,r i hi⟩⟩

theorem Probe.witness (h : Probe s b F G V R T) : ∃ p g, Witness s b F G p g := by
  have one (i : ℕ) (hi : i ∈ range s) :
      ∃ u v, u < b i ∧ (∀ z, (z,u) ∉ F i) ∧ ∀ x, (u,x) ∈ G i → x = v := by
    let A := range (b i) \ (F i).image Prod.snd
    have size : b i < A.card + A.card := by
      have l := h.space i hi
      have e := card_le_card (show range (b i) ⊆ A ∪ (F i).image Prod.snd by
        intro u hu
        by_cases k : u ∈ (F i).image Prod.snd
        · exact mem_union_right _ k
        exact mem_union_left _ (mem_sdiff.mpr ⟨hu,k⟩))
      have c := e.trans (card_union_le _ _)
      have m : ((F i).image Prod.snd).card ≤ s-1 := card_image_le.trans (h.fcost i hi)
      rw [card_range] at c
      omega
    by_contra! no
    have two (u : ℕ) (hu : u ∈ A) :
        ∃ v w : ℕ, (u,v) ∈ G i ∧ (u,w) ∈ G i ∧ v ≠ w := by
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
      have f (v : ℕ) := no u v (mem_range.mp hu) (fun z hz =>
        hn (mem_image.mpr ⟨(z,u),hz,rfl⟩))
      obtain ⟨w,hw,_⟩ := f 0
      obtain ⟨v,hv,ne⟩ := f w
      exact ⟨v,w,hv,hw,ne⟩
    choose! f g l r d using two
    let showAt (f : Word) := A.image fun u => (u,f u)
    have count (k : Word) : (showAt k).card = A.card :=
      card_image_of_injOn fun _ _ _ _ eq => congrArg Prod.fst eq
    have dis : Disjoint (showAt f) (showAt g) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,eq⟩ := mem_image.mp hy
      obtain rfl : v = u := congrArg Prod.fst eq
      exact d v hv (congrArg Prod.snd eq.symm)
    have sub : showAt f ∪ showAt g ⊆ G i := by
      intro x hx
      rcases mem_union.mp hx with a|a
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp a
        exact l u hu
      obtain ⟨u,hu,rfl⟩ := mem_image.mp a
      exact r u hu
    have bound := (card_le_card sub).trans (h.gcost i hi)
    rw [card_union_of_disjoint dis,count,count] at bound
    omega
  choose! p g l r w using one
  exact ⟨p,g,fun i hi => ⟨l i hi,r i hi,w i hi⟩⟩


end
end Erdos1189.Dense.Kc
