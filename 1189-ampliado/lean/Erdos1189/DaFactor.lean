import Erdos1189.DaPrefix

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

variable {n D : ℕ} {V : Pattern} {F : ℕ → Scope} {v S : Scope}

theorem prefix_prod {R : Type*} [CommMonoid R] (h : Layer n D V F)
    {u : ℕ → ℕ} (f : ∀ i ∈ v, u i ∈ F i) (g : ℕ → R) :
    (∏ p ∈ v.image u, g p) = ∏ i ∈ v, g (u i) :=
  Finset.prod_image (h.inj f)

def pickFrom (v : Scope) (u : ∀ i ∈ v, ℕ) (i : ℕ) : ℕ :=
  if h : i ∈ v then u i h else 0

theorem pick_mem {u : ∀ i ∈ v, ℕ} (h : u ∈ v.pi F) :
    ∀ i ∈ v, pickFrom v u i ∈ F i := by
  intro i hi
  simpa [pickFrom,hi] using mem_pi.mp h i hi

theorem Layer.factor {R : Type*} [CommSemiring R] (h : Layer n D V F) (v : Scope) (g : ℕ → R) :
    (∑ S ∈ prefixes F v, ∏ p ∈ S, g p) = ∏ i ∈ v, ∑ p ∈ F i, g p := by
  symm
  rw [Finset.prod_sum v F (fun _ p => g p)]
  refine sum_bij (fun u _ => v.image (pickFrom v u)) (fun u hu => h.assembly (pick_mem hu))
    ?_ ?_ ?_
  · intro u hu t ht eq
    funext i hi
    have H := h.assembly (pick_mem ht)
    have e : pickFrom v u i ∈ v.image (pickFrom v t) := eq ▸ mem_image_of_mem _ hi
    have H' := prefix_unique H hi e (pick_mem hu _ hi) (mem_image_of_mem _ hi) (pick_mem ht _ hi)
    simpa [pickFrom,hi] using H'
  · intro S hs
    obtain ⟨u,hu,rfl⟩ := prefix_select hs
    refine ⟨fun i _ => u i,mem_pi.mpr hu,?_⟩
    exact image_congr (fun i hi => by change i ∈ v at hi; simp [pickFrom,hi])
  · intro u hu
    rw [prefix_prod h (pick_mem hu)]
    conv_rhs => rw [←prod_attach]
    exact prod_congr rfl fun i _ => by simp [pickFrom]

theorem prefix_le_card (h : Layer n D V F) (hv : v ∈ V)
    (hs : S ∈ prefixes F v) : S.card ≤ 600*D := by
  have := h.good.residual _ hv
  exact (prefix_card hs).trans (by omega)

theorem Layer.pickMax (h : Layer n D V F) (hv : v ∈ V) (a : ℕ → ℕ) :
    ∃ S ∈ prefixes F v, ∀ T ∈ prefixes F v, ∏ p ∈ T, a p ≤ ∏ p ∈ S, a p := by
  choose! u hu he using fun i hi => exists_max_image (F i) a (h.haveLeaf i (in_bands hv hi))
  refine ⟨_,h.assembly hu,?_⟩
  intro T ht
  obtain ⟨w,hw,rfl⟩ := prefix_select ht
  rw [prefix_prod h hw,prefix_prod h hu]
  exact prod_le_prod (fun i hi => he i hi _ (hw i hi))

end
end Erdos1189.Dense
