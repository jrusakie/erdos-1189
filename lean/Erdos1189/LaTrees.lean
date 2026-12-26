import Erdos1189.LaGuard

namespace Erdos1189.Sieved.Meter
open Finset Grid Fixed
open scoped Classical

variable {k d H : ℕ} {D : Mask} {c : Piece → ℕ} {ds : List ℕ}

/-- The branches of an unrestricted budget tree do not merge. -/
theorem branches (nd : (d::ds).Nodup) (k : ℕ) (c b : Piece → ℕ) :
    (Fm.generate k c (d::ds) b).card =
      ∑ r ∈ Fm.available k c b d, (Fm.generate k c ds (Fm.rest k c b d r)).card := by
  obtain ⟨out,n⟩ := List.nodup_cons.mp nd
  have nt : d ∉ ds.toFinset := by simpa using out
  rw [Fm.generate,card_biUnion]
  · apply sum_congr rfl
    intro r _
    apply card_image_iff.mpr
    intro a ha f hf eq
    funext j
    by_cases h : j = d
    · subst j
      rw [(Fm.generate_sound n ha).2 _ nt,(Fm.generate_sound n hf).2 _ nt]
    simpa [Function.update_of_ne h] using congrFun eq j
  intro r _ t _ ne
  apply disjoint_left.mpr
  intro a m h
  obtain ⟨u,_,rfl⟩ := mem_image.mp m
  obtain ⟨v,_,eq⟩ := mem_image.mp h
  exact ne (by simpa using congrFun eq.symm d)

/-- Failed tests count too. Each remaining prefix extends in the unrestricted
tree. Disjointness prevents charging the same completion twice at one depth. -/
theorem mark_cost (pos : ∀ x ∈ D, 0 < x) (hc : c ∈ centerKeys k D)
    (pay : Grid.Choice → Tally) (cap : ∀ f, (pay f).2 ≤ H)
    (nd : ds.Nodup) (sub : ∀ x ∈ ds, x ∈ D)
    (S : Mask) (a : Grid.Choice) (b : Piece → ℕ) :
    (mark k c pay ds S a b).2 ≤ (ds.length+1+H) * (Fm.generate k c ds b).card := by
  induction ds generalizing S a b with
  | nil =>
    simp only [mark,Fm.generate,card_singleton,mul_one,List.length_nil]
    split
    · exact Nat.add_le_add_left (cap a) _
    · exact Nat.le_add_right .. 
  | cons d ds ih =>
    have w : 1 ≤ (Fm.generate k c (d::ds) b).card :=
      card_pos.mpr (Fm.generate_nonempty pos hc sub b)
    have t : ∀ x ∈ ds, x ∈ D := fun x hx => sub x (List.mem_cons_of_mem _ hx)
    rw [mark, List.length_cons, show ds.length + 1 + 1 + H = 1+(ds.length+1+H) by omega,
      add_mul,one_mul]
    split
    · rw [gather_cost]
      refine Nat.add_le_add w ?_
      rw [branches nd,Finset.mul_sum]
      exact sum_le_sum (fun r _ => ih (List.nodup_cons.mp nd).2 t _ _ _)
    · exact w.trans (Nat.le_add_right ..)

end Erdos1189.Sieved.Meter
