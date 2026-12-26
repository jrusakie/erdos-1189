import Erdos1189.Endpoint

namespace Erdos1189.Transport
open Finset Grid
variable {A B C S : Mask} {d x n k q : ℕ} {F G : Collection}

theorem Leads.antisymm (h : Leads A B) (g : Leads B A)
    (pos : ∀ a ∈ A, 1 < a) : A = B := by
  apply eq_of_subset_of_card_le _ g.card
  by_contra fail
  have ne : (A \ B).Nonempty := by
    by_contra e
    exact fail (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp e))
  let a := (A \ B).min' ne
  have ma : a ∈ A \ B := min'_mem _ _
  obtain ⟨f,_,hf⟩ := h.cancel.route
  obtain ⟨v,_,hv⟩ := g.cancel.route
  obtain ⟨mb,ba⟩ := hf a ma
  obtain ⟨mc,cb⟩ := hv _ mb
  have pa := Nat.zero_lt_one.trans (pos _ (mem_sdiff.mp ma).1)
  have ab := (min'_le _ _ mc).trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos ba pa) cb)
  have eq : a = f a := le_antisymm ab (Nat.le_of_dvd pa ba)
  exact (mem_sdiff.mp ma).2 (eq.symm ▸ (mem_sdiff.mp mb).1)

theorem Represents.canonical (r : Represents k x F) (s : Represents k x G) :
    basis F = basis G := by
  have step {U V} (a : Represents k x U) (b : Represents k x V) :
      basis U ⊆ basis V := by
    intro D m
    obtain ⟨d,t⟩ := mem_basis.mp m
    obtain ⟨E,e,ed⟩ := b.trim.2 _ (a.1 _ d)
    obtain ⟨C,c,ce⟩ := a.2 _ (b.trim.1 _ e)
    have de := (t C c (ce.trans ed)).trans ce
    rwa [de.antisymm ed (a.1 _ d).1.1]
  exact Subset.antisymm (step r s) (step s r)

/-- Intrinsic characterization of the generators. -/
theorem Represents.mem_iff (r : Represents k x F) :
    A ∈ basis F ↔ Winner k x A ∧ ∀ B, Winner k x B → Leads B A → B = A := by
  constructor
  · intro m
    obtain ⟨a,t⟩ := mem_basis.mp m
    refine ⟨r.1 _ a,fun B w ba => ?_⟩
    obtain ⟨C,c,cb⟩ := r.2 B w
    exact ba.antisymm ((t C c (cb.trans ba)).trans cb) w.1.1
  · rintro ⟨w,z⟩
    obtain ⟨B,h,b⟩ := r.trim.2 _ w
    rwa [← z B (r.trim.1 _ h) b]

end Erdos1189.Transport
