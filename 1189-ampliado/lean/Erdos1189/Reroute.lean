import Erdos1189.EdgeSearch
/-! An alternating search stores one rerouting per reachable left vertex. -/
namespace Erdos1189.Transport.Direct
open Finset Grid
variable {A B C D G M R U T : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

theorem finish_route (v : Route (G.erase a) D f) (p : d ∈ D) (q : d ∣ a)
    (n : ∀ t ∈ G.erase a, f t ≠ d) :
    Route G D (Function.update f a d) := by
  constructor
  · intro x l y m e
    by_cases h : x = a
    · subst x
      by_cases r : y = a
      · exact r.symm
      rw [Function.update_self,Function.update_of_ne r] at e
      exact (n _ (mem_erase.mpr ⟨r,m⟩) e.symm).elim
    by_cases r : y = a
    · subst y
      rw [Function.update_of_ne h,Function.update_self] at e
      exact (n _ (mem_erase.mpr ⟨h,l⟩) e).elim
    rw [Function.update_of_ne h,Function.update_of_ne r] at e
    exact v.1 (mem_erase.mpr ⟨h,l⟩) (mem_erase.mpr ⟨r,m⟩) e
  · intro x l
    by_cases h : x = a
    · subst x
      rw [Function.update_self]
      exact ⟨p,q⟩
    rw [Function.update_of_ne h]
    exact v.2 _ (mem_erase.mpr ⟨h,l⟩)

def Waiting (a : ℕ) (M D R : Mask) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) :=
  a ∈ R ∧ R ⊆ insert a M ∧ ∀ u ∈ R,
    Route ((insert a M).erase u) D (g u) ∧
    (∀ x ∈ (insert a M).erase u, g u x ∈ M.image f) ∧
    ∀ x ∈ M \ R, g u x = f x

theorem initial_route (z : a ∉ M) (p : Route M D f) :
    Waiting a M D {a} f (fun _ => f) := by
  refine ⟨mem_singleton_self _,singleton_subset_iff.mpr (mem_insert_self _ _),?_⟩
  intro u m
  obtain rfl := mem_singleton.mp m
  rw [erase_insert z]
  exact ⟨p,fun _ e => mem_image_of_mem _ e,fun _ _ => rfl⟩

theorem completed_route (w : Waiting a M D R f g)
    (e : edge R (D \ M.image f) id = some (u,d)) :
    Route (insert a M) D (Function.update (g u) u d) := by
  obtain ⟨l,m,t⟩ := edge_hit e
  obtain ⟨p,q,_⟩ := w.2.2 _ l
  obtain ⟨b,n⟩ := mem_sdiff.mp m
  exact finish_route p b t (fun x k r => n (r ▸ q _ k))

theorem rerouted (p : Route M D f) (w : Waiting a M D R f g)
    (z : edge R (M \ R) f = some (u,b)) :
    Waiting a M D (insert b R) f (Function.update g b (Function.update (g u) u (f b))) := by
  obtain ⟨l,q,e⟩ := edge_hit z
  obtain ⟨m,n⟩ := mem_sdiff.mp q
  have hb : b ∈ insert a M := mem_insert_of_mem m
  refine ⟨mem_insert_of_mem w.1,insert_subset hb w.2.1,fun r h => ?_⟩
  have sub : M \ insert b R ⊆ M \ R := sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)
  by_cases y : r = b
  · subst r
    rw [Function.update_self]
    obtain ⟨v,o,t⟩ := w.2.2 _ l
    have d : ((insert a M).erase b).erase u ⊆ (insert a M).erase u := by
      exact erase_subset_erase u (erase_subset _ _)
    have h : b ∈ (insert a M).erase u :=
      mem_erase.mpr ⟨fun f => n (f.symm ▸ l),hb⟩
    have z : Route (((insert a M).erase b).erase u) D (g u) :=
      ⟨v.1.mono (show (↑(((insert a M).erase b).erase u) : Set ℕ) ⊆
        ((insert a M).erase u) from d),fun x r => v.2 _ (d r)⟩
    refine ⟨finish_route z (p.2 _ m).1 e ?_,fun x k => ?_,fun x k => ?_⟩
    · intro x k h'
      have f := v.1 (d k) h (h'.trans (t _ q).symm)
      exact (mem_erase.mp (mem_erase.mp k).2).1 f
    · by_cases s : x = u
      · subst x
        rw [Function.update_self]
        exact mem_image_of_mem _ m
      rw [Function.update_of_ne s]
      exact o x (mem_erase.mpr ⟨s,(mem_erase.mp k).2⟩)
    · have h : x ≠ u := fun h => (mem_sdiff.mp (sub k)).2 (h.symm ▸ l)
      rw [Function.update_of_ne h]
      exact t _ (sub k)
  · rw [Function.update_of_ne y]
    obtain ⟨v,o,t⟩ := w.2.2 r ((mem_insert.mp h).resolve_left y)
    exact ⟨v,o,fun _ k => t _ (sub k)⟩

end Erdos1189.Transport.Direct
